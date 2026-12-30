module

public import Sic.Core.Results
public import Sic.Core.Shape.Recursion
public import Sic.Core.Shape.Results.Substitution
import Sic.Core.Shape.Results.Fields
import Sic.Core.Shape.Results.Lifting

/-!
# Shapes in a Signature With More Entries

This module states that the shape that a signature gives a type lifted is the shape that a signature
with more entries before them gives it, when their names are distinct, or that both give it none.
The lifting of a type asks that the signature declare the lifting of each instance that it lifts,
and the shape of a lifting reads the entries from the lifting on, which an extension does not
change.
A type has no shape when the signature does not declare the lifting of an instance at a position of
its nesting, and may have one in a signature with more entries, which declares it: the statements
suppose that the type is lifted.
They suppose nothing of the order of the liftings, which the existence of the shapes needs, and not
their equality.
The shapes of the nested fields of a constructor of a block of the signature are then the same in
the signature with more entries, when the fields have recursive results, and so is the requirement
of the recursion of a recursor on the block, which reads them.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {v : Lifting.Variables} {md : Mode} {ax : Grade → Multiplicity}

/-! ## Shapes of the Types Lifted

The shape of a type lifted, where no variable has a position, is the same in a signature with more
entries: the instances that it lifts are at positions of its nesting, so that the arguments that
have shapes are those that the lifting lifts, and the lifting that the shape reads is the one that
the signature declares. -/

mutual

theorem Term.Lifts.shape_extends {sig pre : Signature} (hd : (pre ++ sig).Distinct)
    {block : Name → Option Shape.Motive} :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
      ∀ {ν : Nesting Shape.Motive Γ}, ρ.Shapes @ν →
        (∀ (a : Scope.Entry) (x : Var Γ a), ν x = .plain) →
          A.shape v ((pre ++ sig).shapes v md ax) block @ν n =
              A.shape v (sig.shapes v md ax) block @ν n ∧
            n ≠ .plain
  | _, _, _, _, _, _, _, _, .var (x := x) hx _, ν, hν, hp => by
    rcases hν x with ⟨h₁, -⟩ | ⟨_, _, _, -, h₂, -⟩
    · exact nomatch h₁.symm.trans hx
    · exact nomatch (hp _ x).symm.trans h₂
  | _, _, _, _, _, _, _, _, .block _, _, _, _ => ⟨rfl, fun h => nomatch h⟩
  | _, _, _, n, _, _, _, _, .inst (S := S) (D := D) (qs := qs) (ps := ps) _ _ hn _ hνs hasu has hv
      hvn hS _ hL _, ν, hν, hp => by
    obtain ⟨he, hl, hns⟩ := has.shapes_extends hd (block := block) hν hp
    rw [← InstanceArgs.shapes_of_lifts hν hνs hasu hv hvn,
      ← InstanceArgs.shapes_of_lifts hν hνs hasu hv hvn] at he
    rw [← InstanceArgs.shapes_of_lifts hν hνs hasu hv hvn] at hl
    refine ⟨?_, fun h => hS (hns fun μ hμ => ?_)⟩
    · cases n with
      | direct E => exact absurd rfl (hn E)
      | plain | inst _ =>
        simp only [Term.shape, he]
        generalize InstanceArgs.shapes _ _ _ _ _ _ = l at hl ⊢
        match l, hl with
        | some (m :: ms), hl =>
          simp only [Signature.shapes_append hL
            (by rw [hl _ rfl]; exact TypeDeclaration.name_mem_lifting_names) pre hd]
        | some [], _ | none, _ => rfl
    · subst h
      rw [← hνs] at hμ
      exact nomatch List.mem_of_mem_drop hμ

theorem InstanceArgs.Lifts.shapes_extends {sig pre : Signature} (hd : (pre ++ sig).Distinct)
    {block : Name → Option Shape.Motive} :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
      ∀ {ν : Nesting Shape.Motive Γ}, ρ.Shapes @ν →
        (∀ (a : Scope.Entry) (x : Var Γ a), ν x = .plain) →
          as.shapes v ((pre ++ sig).shapes v md ax) block @ν ns =
              as.shapes v (sig.shapes v md ax) block @ν ns ∧
            (∀ l, as.shapes v (sig.shapes v md ax) block @ν ns = some l → l.map (·.1) = S) ∧
            ((∀ μ ∈ ns, μ = .plain) → S = [])
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _ =>
    ⟨rfl, fun _ h => by cases h; rfl, fun _ => rfl⟩
  | _, _, _, ns, _, _, _, _, _, _, .lifted (a := a) (B := B) has hB, ν, hν, hp => by
    obtain ⟨he, hl, -⟩ := has.shapes_extends hd (block := block) hν hp
    obtain ⟨hBe, hn⟩ := hB.shape_extends hd (block := block)
      (Lifting.Shapes.weaken (Lifting.Shapes.liftN a.params.length hν))
      (Nesting.liftN_plain a.params.length hp)
    refine ⟨by rw [InstanceArgs.shapes, InstanceArgs.shapes, he, hBe], fun l h => ?_, fun h => ?_⟩
    · obtain ⟨l₀, h₀, rfl⟩ := InstanceArgs.shapes_snoc_eq_some h
      cases hs : B.shape v (sig.shapes v md ax) block (Nesting.liftN _ @ν) (ns.headD .plain) with
      | some m =>
        simp [hl _ h₀]
      | none =>
        rw [InstanceArgs.shapes, h₀, hs] at h
        simp only at h
        split at h
        · next hq => exact absurd (Nest.isPlain_iff.1 hq) hn
        · exact nomatch h
    · cases ns with
      | nil => exact absurd rfl hn
      | cons μ _ => exact absurd (h μ (.head _)) hn
  | _, _, _, ns, _, _, _, _, _, _, .absent (a := a) (B := B) has _ hn, ν, hν, hp => by
    obtain ⟨he, hl, hS⟩ := has.shapes_extends hd (block := block) hν hp
    have hB : ∀ {lookup : Shape.Lookup},
        B.shape v lookup block (Nesting.liftN _ @ν) .plain = none := fun {lookup} =>
      Term.shape_eq_none_of_avoids fun x hx =>
        absurd (Nesting.liftN_plain a.params.length hp _ x) hx
    refine ⟨by rw [InstanceArgs.shapes, InstanceArgs.shapes, he, hn, hB, hB], fun l h => ?_,
      fun h => hS fun μ hμ => h μ (List.mem_of_mem_tail hμ)⟩
    obtain ⟨l₀, h₀, rfl⟩ := InstanceArgs.shapes_snoc_eq_some h
    rw [hn, hB]
    simp [hl _ h₀]

end

/-! ## Shapes of the Nested Fields

The shapes of the nested fields of a constructor are the same in a signature with more entries, when
the fields have recursive results, whose types are the types of the nested fields lifted. -/

theorem Signature.skeleton_append {sig pre : Signature} (hd : (pre ++ sig).Distinct) {e₀ : Entry}
    (he₀ : e₀ ∈ sig) {D : Name} (hD : D ∈ e₀.names) (qs : List Quality) (ps : List Grade) :
    (pre ++ sig).skeleton D qs ps = sig.skeleton D qs ps := by
  have hf : ∀ e ∈ pre ++ sig, (Entry.skeleton D qs ps e).isSome → D ∈ e.names := fun e _ h =>
    if hn : D ∈ e.names then hn else by rw [Entry.skeleton_of_not_mem hn] at h; exact nomatch h
  unfold Signature.skeleton
  rw [hd.findSome?_eq (List.mem_append_right pre he₀) hD hf,
    (Signature.Distinct.suffix pre hd).findSome?_eq he₀ hD
      fun e he => hf e (List.mem_append_right pre he)]

theorem Signature.blockShapes_append {sig pre : Signature} (hd : (pre ++ sig).Distinct)
    {decl : TypeDeclaration} (hdecl : .typeDeclaration decl ∈ sig) (qs : List Quality)
    (ps : List Grade) (χ : Grade) :
    (pre ++ sig).blockShapes decl.names qs ps χ = sig.blockShapes decl.names qs ps χ := by
  funext D
  unfold Signature.blockShapes
  split
  · next hD => rw [Signature.skeleton_append hd hdecl hD]
  · rfl

theorem Terms.ResultTypes.shape_extends {sig pre : Signature} (hd : (pre ++ sig).Distinct)
    {block : Name → Option Shape.Motive} :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {ps : List Parameter} →
      {As xs : Terms k Δ} → {ps' : List Parameter} → {R : Telescope k Δ' ps'} →
      {πs : List Grade} → Terms.ResultTypes sig v ρ ns ps As xs R πs →
      ρ.Shapes Nesting.plain →
      ∀ (l : Nat) (n : Nest Name) (A : Term k Δ), ns[l]? = some n → As.get l = some A →
        A.shape v ((pre ++ sig).shapes v md ax) block Nesting.plain n =
          A.shape v (sig.shapes v md ax) block Nesting.plain n
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, hn, _ => nomatch hn
  | _, _, _, _, _, _, _, _, _, _, .plain _, _, 0, _, A, hn, _ => by
    cases hn
    have hA : ∀ {lookup : Shape.Lookup}, A.shape v lookup block Nesting.plain .plain = none :=
      Term.shape_eq_none_of_avoids fun _ hx => absurd rfl hx
    exact hA.trans hA.symm
  | _, _, _, _, _, _, _, _, _, _, .recursive _ _, _, 0, _, _, hn, hA => by
    cases hn
    cases hA
    rfl
  | _, _, _, _, _, _, _, _, _, _, .nested hA' _, hρ, 0, _, _, hn, hA => by
    cases hn
    cases hA
    exact (hA'.shape_extends hd hρ fun _ _ => rfl).1
  | _, _, _, _, _, _, _, _, _, _, .plain h, hρ, l + 1, n, A, hn, hA =>
    h.shape_extends hd hρ l n A hn hA
  | _, _, _, _, _, _, _, _, _, _, .recursive _ h, hρ, l + 1, n, A, hn, hA =>
    h.shape_extends hd hρ.weaken l n A hn hA
  | _, _, _, _, _, _, _, _, _, _, .nested _ h, hρ, l + 1, n, A, hn, hA =>
    h.shape_extends hd hρ.weaken l n A hn hA

theorem Telescope.length_nestedShapes {lookup : Shape.Lookup}
    {block : Name → Option Shape.Motive} (names : List Name) :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) →
      (Θ.nestedShapes v lookup block names).length = ps.length
  | _, [], .nil => rfl
  | _, _ :: _, .cons _ _ _ Θ => congrArg (· + 1) (Telescope.length_nestedShapes names Θ)

theorem Constructor.ResultTypes.nestedShapes_append {sig pre : Signature}
    (hd : (pre ++ sig).Distinct) {decl : TypeDeclaration} (hdecl : .typeDeclaration decl ∈ sig)
    {Γ : Scope} {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {I : Instance decl.sorts decl.grades} {ls : Fin decl.levels → Level k}
    {as : InstanceArgs k Γ decl.scope} {qs : List Quality} {ls' : List (Level k)}
    {ps : List Grade} {lC : Level k} {χ : Grade} {Cs : Motives k Γ} {ps' : List Parameter}
    {R : Telescope k (Γ.extend (con.params I).length) ps'} {πs : List Grade} {Δ' : Scope}
    {nv : Nat} {Θ : Telescope k Γ (List.replicate nv ⟨.zero, .zero⟩)}
    {as' : InstanceArgs k Γ (Δ'.extend nv)}
    (h : Constructor.ResultTypes sig v con I decl.names ls as
      (Lifting.ofMotives decl.names qs ls' ps Θ as' lC χ Cs) R πs) :
    con.nestedShapes (pre ++ sig) v md ax decl.names qs ps χ I =
      con.nestedShapes sig v md ax decl.names qs ps χ I := by
  unfold Constructor.nestedShapes
  rw [Signature.blockShapes_append hd hdecl]
  refine List.ext_getElem? fun l => ?_
  by_cases hl : l < (con.params I).length
  · obtain ⟨n, hn⟩ : ∃ n, ((con.fields I).nest decl.names)[l]? = some n :=
      ⟨_, List.getElem?_eq_getElem (by rw [Telescope.length_nest]; exact hl)⟩
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1
      ((Telescope.get_types_isSome (con.fieldsAt I ls as) l).2 hl)
    rw [Telescope.nestedShapes_types decl.names ls (con.fields I) as.toSubst l hA hn,
      Telescope.nestedShapes_types decl.names ls (con.fields I) as.toSubst l hA hn,
      Terms.ResultTypes.shape_extends hd h (Lifting.ofMotives_shapes _) l n A hn hA]
  · rw [List.getElem?_eq_none (by rw [Telescope.length_nestedShapes]; omega),
      List.getElem?_eq_none (by rw [Telescope.length_nestedShapes]; omega)]

theorem Telescope.nest_of_nestedShapes {lookup : Shape.Lookup}
    {block : Name → Option Shape.Motive}
    (hb : ∀ D μ, block D = some μ → ∃ K, μ.next = .recursor K) (names : List Name) :
    {Γ : Scope} → {ps : List Parameter} → (Θ : Telescope k Γ ps) → {l : Nat} → {σ : Shape} →
      (Θ.nestedShapes v lookup block names)[l]? = some (some σ) →
        ∃ ms, (Θ.nest names)[l]? = some (.inst ms)
  | _, [], .nil, _, _, h => nomatch h
  | Γ, _ :: _, .cons _ _ A Θ, l + 1, _, h =>
    Telescope.nest_of_nestedShapes hb names Θ h
  | Γ, _ :: _, .cons _ _ A Θ, 0, σ, h => by
    simp only [Telescope.nestedShapes, List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [Telescope.nest, List.getElem?_cons_zero, Option.some.injEq]
    have h₀ : ∀ (a : Scope.Entry) (x : Var Γ a), (Nesting.plain : Nesting Shape.Motive Γ) x =
        .plain := fun _ _ => rfl
    cases hn : A.blockNest names with
    | inst ms => exact ⟨ms, rfl⟩
    | plain =>
      rw [hn, Term.shape_eq_none_of_avoids (A := A) (ν := Nesting.plain)
        fun x hx => absurd (h₀ _ x) hx] at h
      exact nomatch h
    | direct E =>
      rw [hn] at h
      exfalso
      cases A with
      | inst _ _ _ _ _ =>
        simp only [Term.shape] at h
        cases hE : block E with
        | none => rw [hE] at h; exact nomatch h
        | some μ =>
          rw [hE] at h
          obtain ⟨K, hK⟩ := hb E μ hE
          obtain ⟨next, f, o⟩ := μ
          cases hK
          exact nomatch h
      | var x _ => exact nomatch h
      | sort _ => exact nomatch h
      | const _ _ _ _ => exact nomatch h
      | ctor _ _ _ _ _ _ _ => exact nomatch h
      | recursor _ _ _ _ _ _ _ _ _ _ _ _ => exact nomatch h
      | obs _ _ _ _ _ _ _ _ => exact nomatch h
      | corec _ _ _ _ _ _ _ _ _ => exact nomatch h
      | equality _ _ _ _ _ => exact nomatch h
      | refl _ _ _ _ => exact nomatch h
      | transp _ _ _ _ _ _ => exact nomatch h
      | propExt _ _ _ _ _ => exact nomatch h
      | proj _ _ _ _ _ => exact nomatch h
      | coind _ _ _ _ _ _ _ _ _ _ => exact nomatch h

theorem Constructor.nest_of_nestedShapes {j g k' : Nat} {Δ : Scope} {sig : Signature}
    {names : List Name} {qs : List Quality} {ps : List Grade} {χ : Grade}
    {con : Constructor j g k' Δ} {I : Instance j g} {l : Nat} {σ : Shape}
    (h : (con.nestedShapes sig v md ax names qs ps χ I)[l]? = some (some σ)) :
    ∃ ms, ((con.fields I).nest names)[l]? = some (.inst ms) :=
  Telescope.nest_of_nestedShapes (fun D μ hD => by
    unfold Signature.blockShapes at hD
    split at hD
    · cases hD; exact ⟨_, rfl⟩
    · exact nomatch hD) names _ h

/-! ## Requirement of the Recursion

The requirement of the recursion on a block is the same in a signature with more entries, when the
shapes of its nested fields are. -/

theorem TypeDeclaration.recursionRequirement_append {sig pre : Signature} {decl : TypeDeclaration}
    {m : Mode} {χ : Grade} {qs : List Quality} {ps : List Grade}
    {I : Instance decl.sorts decl.grades}
    (h : ∀ (c : decl.DataCase) (ax : Grade → Multiplicity),
      c.con.nestedShapes (pre ++ sig) v m ax decl.names qs ps χ I =
        c.con.nestedShapes sig v m ax decl.names qs ps χ I) :
    decl.recursionRequirement (pre ++ sig) v m χ qs ps I =
      decl.recursionRequirement sig v m χ qs ps I := by
  have hn : decl.nestedPairs (pre ++ sig) v m χ qs ps I = decl.nestedPairs sig v m χ qs ps I := by
    funext ax
    unfold TypeDeclaration.nestedPairs
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    rw [h ⟨i, x.1, x.2.1, x.2.2, hi⟩ ax]
  rw [TypeDeclaration.recursionRequirement, hn]
  rfl

end Sic.Core
