module

public import Sic.Core.Typing
import Sic.Core.Positivity.Reflection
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

A term typed in the signature has none either at a substitution whose abstractions give none, such
as the one that gives the type variables of a block the types of the block.

It follows that the result of a destructor of a codata type holds no type that neither the signature
of its declaration nor its block declares, as its liftings, since each of its destructors is typed
in this signature.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-- The abstractions that the substitution `θ` gives, renamed and instantiated at arguments without
position at the mark, have none. -/
def Subst.Unmarked {α : Type} (mark : Name → Option α) {Γ Δ : Scope} (θ : Subst k Γ Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e) {Ψ : Scope} (w : Ren Ψ Γ) (us : Args k Ψ e.params),
    (us.nest mark Nesting.plain).all Nest.isPlain = true →
      (((θ x).rename (Ren.liftN _ w)).instantiate us).nest mark Nesting.plain = .plain

section

variable {α : Type} {mark : Name → Option α}

theorem Subst.Unmarked.id (mark : Name → Option α) (Γ : Scope) :
    Subst.Unmarked mark (fun x => Var.eta x : Subst k Γ Γ) := fun x _ _ us _ => by
  rw [Var.eta_rename, Var.eta_instantiate]
  rfl

theorem Subst.Unmarked.lift {Γ Δ : Scope} {θ : Subst k Γ Δ} (h : θ.Unmarked mark)
    {e₀ : Scope.Entry} : Subst.Unmarked mark (Subst.lift (e := e₀) θ) := fun x _ w us hus => by
  cases x with
  | zero =>
    simp only [Subst.lift]
    rw [Var.eta_rename, Var.eta_instantiate]
    rfl
  | succ x =>
    simp only [Subst.lift]
    rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)]
    exact h x _ us hus

theorem Subst.Unmarked.liftN : (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} → θ.Unmarked mark →
    Subst.Unmarked mark (Subst.liftN n θ)
  | 0, _, _, _, h => h
  | n + 1, Γ, Δ, _, h => Subst.Unmarked.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

theorem Subst.Unmarked.instantiate {Γ Δ : Scope} {θ : Subst k Γ Δ} (h : θ.Unmarked mark)
    {e : Scope.Entry} (x : Var Δ e) (us : Args k Γ e.params)
    (hus : (us.nest mark Nesting.plain).all Nest.isPlain = true) :
    ((θ x).instantiate us).nest mark Nesting.plain = .plain := by
  have h' := h x (fun y => y) us hus
  rwa [Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl)] at h'

end

private theorem nest_subst_eq_plain_conclusion : Derivations.Conclusion
    (hasType := fun sig {k Δ} _ t _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Γ : Scope} {θ : Subst k Γ Δ},
        θ.Unmarked mark → (t.subst θ).nest mark Nesting.plain = .plain)
    (hasArgs := fun sig {k Δ _} _ ts _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Γ : Scope} {θ : Subst k Γ Δ},
        θ.Unmarked mark → ((ts.subst θ).nest mark Nesting.plain).all Nest.isPlain = true)
    (hasInstanceArgs := fun sig {k Δ _} _ as _ _ => ∀ {α : Type} (mark : Name → Option α),
      (∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) → ∀ {Γ : Scope} {θ : Subst k Γ Δ},
        θ.Unmarked mark → ((as.subst θ).nest mark Nesting.plain).all Nest.isPlain = true) := by
  apply Derivations.induction
  case hasType_var =>
    intros
    rename_i hθ
    rw [Term.subst]
    exact hθ.instantiate _ _ rfl
  case hasType_secondOrder =>
    refine fun _ _ hts_ih => fun {_} mark hm {_ _} hθ => ?_
    rw [Term.subst]
    exact hθ.instantiate _ _ (hts_ih mark hm hθ)
  case hasType_inst =>
    refine fun h _ _ _ has_ih => fun {_} mark hm {_ _} hθ => ?_
    obtain ⟨hmem, ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩⟩ := h
    · rw [Term.subst, Term.nest, hm _ hmem _ (TypeDeclaration.name_mem_names hT)]
      show Nest.ofArgs _ = _
      rw [Nest.ofArgs, has_ih mark hm hθ]
      rfl
    rw [Term.subst, Term.nest, hm _ hmem _ (TypeDeclaration.codata_name_mem_names hT)]
    show Nest.ofArgs _ = _
    rw [Nest.ofArgs, has_ih mark hm hθ]
    rfl
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasArgs_nil => intros; rfl
  case hasArgs_cons =>
    refine fun _ _ ht_ih hts_ih => fun {_} mark hm {_ _} hθ => ?_
    rw [Args.subst, Args.nest, List.all_cons, ht_ih mark hm hθ, hts_ih mark hm hθ]
    rfl
  case hasInstanceArgs_nil => intros; rfl
  case hasInstanceArgs_var =>
    refine fun _ _ has_ih ha_ih => fun {_} mark hm {_ _} hθ => ?_
    unfold InstanceArgs.subst InstanceArgs.nest
    rw [List.all_cons, Bool.and_eq_true, Nesting.liftN_plain_eq]
    exact ⟨congrArg Nest.isPlain (ha_ih mark hm (hθ.liftN 0)), has_ih mark hm hθ⟩
  case hasInstanceArgs_secondOrder =>
    refine fun _ _ has_ih ha_ih => fun {_} mark hm {_ _} hθ => ?_
    rw [InstanceArgs.subst]
    unfold InstanceArgs.nest
    rw [List.all_cons, Nesting.liftN_plain_eq, ha_ih mark hm (hθ.liftN _), has_ih mark hm hθ]
    rfl
  all_goals intros; first | rfl | trivial | (rw [Term.subst]; rfl)

theorem HasType.nest_subst_eq_plain {Δ : Scope} {ctx : Context k Δ} {t A : Term k Δ}
    (h : HasType sig ctx t A) {α : Type} (mark : Name → Option α)
    (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) {Γ : Scope} {θ : Subst k Γ Δ}
    (hθ : θ.Unmarked mark) : (t.subst θ).nest mark Nesting.plain = .plain :=
  nest_subst_eq_plain_conclusion.hasType h mark hm hθ

theorem HasType.nest_eq_plain {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ}
    (h : HasType sig ctx t A) {α : Type} (mark : Name → Option α)
    (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) {Λ : Nesting α Γ}
    (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) : t.nest mark @Λ = .plain := by
  obtain rfl : @Λ = @Nesting.plain α Γ := funext fun e => funext (hΛ e)
  have h' := nest_subst_eq_plain_conclusion.hasType h mark hm (Subst.Unmarked.id mark Γ)
  rwa [Term.subst_id_of fun _ => rfl] at h'

theorem HasArgs.nest_eq_plain {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
    {ts : Args k Γ ps} {Θ : Telescope k Γ ps} (h : HasArgs sig ctx ts Θ) {α : Type}
    (mark : Name → Option α) (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none)
    {Λ : Nesting α Γ} (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) :
    (ts.nest mark @Λ).all Nest.isPlain = true := by
  obtain rfl : @Λ = @Nesting.plain α Γ := funext fun e => funext (hΛ e)
  have h' := nest_subst_eq_plain_conclusion.hasArgs h mark hm (Subst.Unmarked.id mark Γ)
  rwa [Args.subst_id_of fun _ => rfl] at h'

theorem HasInstanceArgs.nest_eq_plain {Γ Δ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ Δ} {params : Context k Δ} (h : HasInstanceArgs sig ctx as params)
    {α : Type} (mark : Name → Option α) (hm : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none)
    {Λ : Nesting α Γ} (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x = .plain) :
    (as.nest mark @Λ).all Nest.isPlain = true := by
  obtain rfl : @Λ = @Nesting.plain α Γ := funext fun e => funext (hΛ e)
  have h' := nest_subst_eq_plain_conclusion.hasInstanceArgs h mark hm (Subst.Unmarked.id mark Γ)
  rwa [InstanceArgs.subst_id_of fun _ => rfl] at h'

theorem Destructors.Plain.cons {Γ : Scope} {ns : List Name} {names : List Name} {d : Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {κs : List (Universe k)}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} (hB : B.blockNest names = .plain)
    (hds : ds.Plain names) : (Destructors.cons (d := d) p q ς Θ κs B κ ψ ds).Plain names :=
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
destructor typed in it. -/
theorem WfDestructors.plain_of_fresh {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
    {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) {N : Name} (hN : ∀ e ∈ sig, N ∉ e.names)
    (hfresh : N ∉ decl.names)
    (has : (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true) :
    ds.Plain [N] := by
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sig decl _ {_ _} _ as _ ds _ _ => ∀ {N : Name},
        (∀ e ∈ sig, N ∉ e.names) → N ∉ decl.names →
          (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true → ds.Plain [N]) from
    H.wfDestructors h hN hfresh has
  have hw : ∀ {k : Nat} {Γ' Γ : Scope} {Δ : Scope} {α : Ren Γ' Γ} {N : Name}
      {as : InstanceArgs k Γ Δ},
      (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
        ((as.rename α).nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true :=
    fun has => by
      rw [InstanceArgs.nest_rename _ _ (fun _ _ => rfl)]
      exact has
  have hm : ∀ {sig : Signature} {N : Name}, (∀ e ∈ sig, N ∉ e.names) →
      ∀ e ∈ sig, ∀ D ∈ e.names, Nest.marks [N] id D = none := fun hN e he D hD => by
    simp only [Nest.marks, List.mem_singleton, ite_eq_right_iff, reduceCtorEq]
    rintro rfl
    exact hN e he hD
  have hB : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {B A : Term k Γ}
      {N : Name}, HasType sig ctx B A → (∀ e ∈ sig, N ∉ e.names) → B.blockNest [N] = .plain :=
    fun hB hN => hB.nest_eq_plain _ (hm hN) fun _ _ => rfl
  have hinst : ∀ {decl : TypeDeclaration} (ι : Instance decl.sorts decl.grades) {D N : Name}
      {Γ : Scope} {as : InstanceArgs decl.levels Γ decl.uniformScope}
      {bs : Args decl.levels Γ decl.varyingParams}, D ∈ decl.names → N ∉ decl.names →
        (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
        (bs.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
          (decl.blockInstance ι D (as.withVarying bs)).blockNest [N] = .plain :=
    fun {_} _ {D N _ _ _} hD hfresh has hbs => by
      have hD' : ¬ D = N := fun h => hfresh (h ▸ hD)
      simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks,
        List.mem_singleton, hD', ↓reduceIte, Nest.ofArgs, InstanceArgs.nest_withVarying,
        List.all_append, List.all_reverse, hbs, has, Bool.and_self]
  have hu : ∀ {decl : TypeDeclaration} {Γ Γ' : Scope} {α : Ren Γ' Γ} {N : Name}
      {as : InstanceArgs decl.levels Γ decl.scope},
      (as.nest (Nest.marks [N] id) Nesting.plain).all Nest.isPlain = true →
        (((as.rename α).uniform decl.varying).nest (Nest.marks [N] id) Nesting.plain).all
          Nest.isPlain = true := fun {_ _ _ _ _ as} has => by
    rw [InstanceArgs.nest_split _ _ _ as, List.all_append, Bool.and_eq_true] at has
    rw [InstanceArgs.uniform_rename]
    exact hw has.2
  apply Derivations.induction
  case wfDestructors_nil =>
    exact fun _ _ => fun {_} _ _ _ ν hν => nomatch (hν : ν ∈ ([] : List (Nest Name)))
  case wfDestructors_cons =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_} hN hfresh has =>
      Destructors.Plain.cons (hB hB' hN) (hds_ih hN hfresh (hw has))
  case wfDestructors_nested =>
    exact fun _ _ _ hB' _ _ _ _ _ hds_ih => fun {_} hN hfresh has =>
      Destructors.Plain.cons (hB hB' hN) ((hds_ih hN hfresh has).rename _)
  case wfDestructors_recursive =>
    exact fun hD _ hbs _ _ _ _ hds_ih => fun {_} hN hfresh has =>
      Destructors.Plain.cons (hinst _ hD hfresh (hu has)
        (hbs.nest_eq_plain _ (hm hN) fun _ _ => rfl)) ((hds_ih hN hfresh has).rename _)
  case wfDestructors_nestedBlock =>
    refine fun {_ decl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ hA₀ _ _ _ _ _ _ _ _ hds_ih =>
      fun {_} hN hfresh has => Destructors.Plain.cons
        (hA₀.nest_subst_eq_plain _ (hm hN) fun x _ w us hus => ?_)
        ((hds_ih hN hfresh has).rename _)
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Var.eta_rename,
        Var.eta_instantiate]
      rfl
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, hz⟩ := Subst.snocNames_liftBy decl.names z
      rw [TypeDeclaration.blockFamilies, hz, decl.blockInstance_boundVarying_instantiate]
      refine hinst _ hD hfresh ?_ hus
      rw [← InstanceArgs.uniform_rename]
      exact hu (hw has)
  all_goals intros; trivial

end Sic.Core
