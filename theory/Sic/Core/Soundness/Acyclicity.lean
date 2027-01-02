module

public import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Syntax.Signature

/-!
# Acyclicity of the Data Types with One Constructor

This module states that a data type with a closed term is accessible, when the constants have a
meaning, for the relation between a type of a block with exactly one constructor and the types of
the recursive fields of this constructor.
A recursor that erases its term recurses on `↯` along this relation, from the type of its term to
the type of a recursive field of its only case, so that these recursions end on a type with a closed
term.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Relation

A type with exactly one constructor is above the types of the recursive fields of this constructor.
-/

/-- `D' ≺ D`: the data type `D` of the block of the type declaration `decl` has exactly one
constructor, of which a recursive field, at the instance `I`, is of the type `D'`, so that a closed
term of `D` holds one of `D'` when the constants have a meaning. -/
def TypeDeclaration.Below (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    (D' D : Name) : Prop :=
  ∃ T ∈ decl.dataTypes, T.name = D ∧ ∃ c, T.constructors = [c] ∧
    some D' ∈ (c.fields I).recursion decl.names

/-! ## Closed Terms

A closed term of a type holds a closed term of the type of each recursive field of its constructor,
and the equality of the canonical terms of a block, or the truth of its propositions, is the least
one, so that a type with a closed term is accessible.
The constants of the signature have a meaning there, that of the interpretation: a constant without
meaning may be a closed term of a type whose only constructor holds a term of the same type. -/

section

variable {sig : Signature} {ι : Interpretation}

theorem Terms.NestedRel.exists_of_mem {n : Nat} {s : Quality} {L : Name → NestLeaf} {D : Name} :
    {ps : List Parameter} → (ns : List (Nest Name)) → (Θ : Telescope 0 [] ps) →
    (ts us : Args 0 [] ps) → ns.length = ps.length →
    Terms.NestedRel sig ι n s L ns Θ ts.terms us.terms → some D ∈ ns.map Nest.blockName →
    ∃ A t u, L D A t u
  | [], [], .nil, .nil, .nil, _, _, h => nomatch h
  | _ :: _, ν :: ns, .cons _ _ A Θ, .cons t ts, .cons u us, hl, hN, hm => by
    rcases List.mem_cons.1 hm with he | hm
    · cases ν with
      | direct D' =>
        cases he
        obtain ⟨F, hF, hFt⟩ := hN.1 (fun h => nomatch h)
        cases hF with
        | direct _ => exact ⟨A, t, u, hFt⟩
      | plain => cases he
      | inst _ => cases he
    · exact Terms.NestedRel.exists_of_mem ns _ ts us (Nat.succ.inj hl) hN.2 hm
  | [], _ :: _, _, _, _, hl, _, _ => nomatch hl
  | _ :: _, [], _, _, _, hl, _, _ => nomatch hl

/-- A type is accessible when the fields of one of its constructors are related, by relations that
only relate terms at the positions of accessible types. -/
theorem TypeDeclaration.acc_below_of_telRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hn : decl.names.Nodup) {I : Instance decl.sorts decl.grades}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {n : Nat} {s : Quality} {L : Name → NestLeaf}
    (hL : ∀ D A t u, L D A t u → Acc (decl.Below I) D) {Θ : Telescope 0 [] (c.params I)}
    {S : FieldsRel} (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s
      (fun i => ((c.fields I).nestAt decl.names i).map L) Θ S)
    {ts us : Terms 0 []} (hS : S ts us) : Acc (decl.Below I) T.name := by
  refine Acc.intro _ fun D ⟨T₀, hT₀, hn₀, c₀, hc₀, hm⟩ => ?_
  cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup hn) hT₀ hT hn₀
  rw [hc₀] at hc
  cases List.mem_singleton.1 hc
  rw [Telescope.recursion_eq_map_nest] at hm
  obtain ⟨ts, us, rfl, rfl⟩ := TelRel.exists_args hd h _ _ hS
  obtain ⟨A, t, u, hx⟩ := Terms.NestedRel.exists_of_mem _ _ ts us (Telescope.length_nest _ _)
    (TelRel.nestedRel hd h ((c.fields I).nest decl.names) (fun _ => rfl) _ _ hS) hm
  exact hL D A t u hx

/-- A data type with a closed term is accessible, when the constants have a meaning. -/
theorem ValidTypeDeclaration.acc_below (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {as : InstanceArgs 0 [] decl.scope} (has : EqSubst sig ι hI.params as.toSubst as.toSubst)
    {t : Term 0 []} (ht : ValidTerm₀ sig ι t (.inst T.name qs ls ps as)) :
    Acc (decl.Below hI.inst) T.name := by
  have hn := hd.nodup hdecl
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  have hA := decl.instanceRel_inst (sig := sig) (ι := ι) hI T.name has
  have hinst : Computesι sig ι (.inst T.name qs ls ps as) (.inst T.name qs ls ps as) :=
    (Whnf.inst ..).computes
  cases hs : (decl.sort hI.inst).quality with
  | type =>
    obtain ⟨hS, -, -⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hU := levelRel_univ_iff.2
      (hv.univRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _) hA)
    obtain ⟨_, v, w, R, hv', -, -, hR, hrel⟩ := ht.2.1 (Computesι.not_computesToProp hd hinst hU)
    cases Computesι.det hd hinst hv'
    refine Family.lfp_least (X := fun D _ _ => Acc (decl.Below hI.inst) D)
      (fun _ _ _ _ _ => .rfl) (fun _ A hA' _ hp => ?_)
      ((HasEq.unique hd hR (.univ _ hU) _ _).1 hrel)
    obtain ⟨T', hT', rfl, con, hcon, _, _, -, -, hx⟩ := hp
    obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hA'
    exact TypeDeclaration.acc_below_of_telRel hd hn hT' hcon
      (fun D A t u h => have ⟨_, _, _, _, h⟩ := h A (Term.LevelEquiv.refl _); h)
      (hS _ (fun _ _ _ _ _ => .rfl) T' hT' con hcon ls' (hI.levelEquiv hls'.symm) as' hA') hx
  | prop =>
    obtain ⟨hS, -, -⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hP := levelRel_prop_iff.2
      (hv.propRel_at hd hdecl hI hadm hs hT (Level.ListEquiv.refl _) hA)
    refine Family.lfp_least (X := fun D _ _ => Acc (decl.Below hI.inst) D)
      (fun _ _ _ _ _ => .rfl) (fun _ A hA' _ hp => ?_) (ht.prop_true hinst hP)
    obtain ⟨T', hT', rfl, con, hcon, _, hx⟩ := hp
    obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hA'
    exact TypeDeclaration.acc_below_of_telRel hd hn hT' hcon
      (fun D A t u h => h A (Term.LevelEquiv.refl _))
      (hS _ (fun _ _ _ _ _ => .rfl) T' hT' con hcon ls' (hI.levelEquiv hls'.symm) as' hA') hx

end

end Sic.Core
