module

public import SicFront.Translation
import Sic.Core.Canonicity
import SicFront.Checking.Signature

/-!
# Typing of the names

This module supports `SicFront/Checking.lean` with the typing, the usage and the ownership of the
names in the signature of a file: `Bool` is a type of the universe `U_0`, every other name in scope
is a term of `Bool`, a constructor of the prelude or a constant above whose type is `Bool`, and no
term of `Bool` is a type, by the canonicity of the closed terms.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The instance `Bool` of the prelude, the term of the core of the name `Bool`. -/
abbrev Prelude.boolInst : Term 0 [] := .inst "Bool" [] [] [] .nil

/-- The prelude declares the data type `Bool` in each signature that holds its declaration. -/
theorem Prelude.hasDataType_bool {sig : Signature} (h : .typeDeclaration Prelude.bool ∈ sig) :
    sig.HasDataType "Bool" Prelude.bool Prelude.boolType :=
  ⟨h, List.mem_singleton_self _, rfl⟩

/-- The instance `Bool` has no level, sort nor grade arguments, as many as its declaration has
variables. -/
theorem Prelude.bool_asMany : Prelude.bool.AsMany (k := 0) [] [] [] := ⟨⟨rfl, rfl⟩, rfl⟩

/-- `Bool` is a type of the universe `U_0`. -/
theorem Prelude.hasType_bool {sig : Signature} (hsig : WfSig sig)
    (h : .typeDeclaration Prelude.bool ∈ sig) :
    HasType sig .empty Prelude.boolInst (.sort ⟨.type, .zero⟩) :=
  .inst ⟨h, .inl ⟨_, List.mem_singleton_self _, rfl⟩⟩ Prelude.bool_asMany trivial
    (.nil (.empty hsig))

/-- `false` and `true` are terms of `Bool`. -/
theorem Prelude.hasType_ctor {sig : Signature} (hsig : WfSig sig)
    (h : .typeDeclaration Prelude.bool ∈ sig) {con : Constructor 0 0 0 []}
    (hc : con ∈ Prelude.boolType.constructors) :
    HasType sig .empty (.ctor "Bool" [] [] [] .nil con.name .nil) Prelude.boolInst :=
  match con, hc with
  | _, .head _ =>
    .ctor (Prelude.hasDataType_bool h) List.mem_cons_self Prelude.bool_asMany trivial
      (.nil (.empty hsig)) (ts := .nil) (.nil (.empty hsig))
  | _, .tail _ (.head _) =>
    .ctor (Prelude.hasDataType_bool h) (List.mem_cons_of_mem _ List.mem_cons_self)
      Prelude.bool_asMany trivial (.nil (.empty hsig)) (ts := .nil) (.nil (.empty hsig))

/-- No closed term of `Bool` is a type, in the signature of a file: by the canonicity of the closed
terms, a term of `Bool` computes to a constructor, and a term of a sort to none. -/
theorem Prelude.not_hasType_bool_sort {file : File} {os : List Grade} {t : Term 0 []}
    {κ : Universe 0} (hb : HasType (file.signature os) .empty t Prelude.boolInst)
    (hκ : HasType (file.signature os) .empty t (.sort κ)) : False := by
  let ι : Interpretation := fun _ _ => .sort ⟨.type, .zero⟩
  have hι : ValidInterpretation ι (file.signature os) := fun c h =>
    absurd h (File.not_mem_signature_constantDeclaration c)
  obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := hb.computes_ctor hι
    (Prelude.hasDataType_bool File.mem_signature_bool) (η := Fin.elim0) (Whnf.inst ..).computes
    Prelude.bool_asMany rfl
  exact hκ.not_computes_ctor hι (Whnf.sort _).computes hc

/-- The name `Bool` resolves to the instance `Bool`. -/
theorem Name.resolve_of_toString_eq {n : Name} (h : n.toString = "Bool") :
    n.resolve = Prelude.boolInst := by
  simp only [Name.resolve, h]

/-- A name of the prelude other than `Bool` resolves to a constructor of `Bool`. -/
theorem Name.resolve_of_mem_names {n : Name} (h : n.bytes ∈ Prelude.names)
    (hb : n.toString ≠ "Bool") :
    ∃ con ∈ Prelude.boolType.constructors,
      n.resolve = .ctor "Bool" [] [] [] .nil con.name .nil := by
  have hs : n.toString = "false" ∨ n.toString = "true" := by
    have := Prelude.mem_names_iff.1 h
    simp only [Prelude.boolType, Prelude.falseCtor, Prelude.trueCtor, List.map, List.mem_cons,
      List.not_mem_nil, or_false, Name.toCore, Sic.Core.Name.base.injEq] at this
    exact this.resolve_left hb
  rcases hs with hs | hs
  · exact ⟨_, List.mem_cons_self, by simp only [Name.resolve, hs]; rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [Name.resolve, hs]; rfl⟩

/-- A name that a definition of a file defines resolves to the constant of this definition. -/
theorem Name.resolve_of_mem_file {n : Name} {pre : File} (h : n.bytes ∈ pre.map (·.name.bytes))
    (hp : n.bytes ∉ Prelude.names) :
    ∃ j, ∃ hj : j < pre.length, pre[j].name = n ∧ n.resolve = .const n.toCore [] [] [] := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  refine ⟨j, hj, ?_, Name.resolve_of_not_mem hp⟩
  cases n
  cases hn : pre[j].name
  simp only [Name.mk.injEq]
  rw [hn] at he
  exact he

/-- The entry of each definition of a file is in its signature. -/
theorem File.entry_mem_signature {pre : File} {os : List Grade} {j : Nat} (hj : j < pre.length)
    (hos : os.length = pre.length) : pre[j].entry os[j] ∈ pre.signature os :=
  File.mem_signature.2
    (.inr ⟨_, List.getElem_mem (show j < (pre.zip os).length by simp [hos, hj]), by simp⟩)

/-- In a well-formed signature of a file whose types are all `Bool`, a name in scope other than
`Bool` is a term of `Bool`. -/
theorem Name.hasType_resolve {n : Name} {pre : File} {os : List Grade}
    (hos : os.length = pre.length) (hsig : WfSig (pre.signature os))
    (htypes : ∀ d ∈ pre, d.type.toString = "Bool")
    (hn : n.bytes ∈ Prelude.names ++ pre.map (·.name.bytes)) (hb : n.toString ≠ "Bool") :
    HasType (pre.signature os) .empty n.resolve Prelude.boolInst := by
  by_cases hp : n.bytes ∈ Prelude.names
  · obtain ⟨con, hc, he⟩ := Name.resolve_of_mem_names hp hb
    rw [he]
    exact Prelude.hasType_ctor hsig File.mem_signature_bool hc
  · obtain ⟨j, hj, rfl, he⟩ :=
      Name.resolve_of_mem_file ((List.mem_append.1 hn).resolve_left hp) hp
    rw [he]
    have ht := Name.resolve_of_toString_eq (htypes _ (List.getElem_mem hj))
    have := HasType.const (ctx := (.empty : Context 0 [])) (.empty hsig)
      (.constantDefinition (File.entry_mem_signature hj hos)) (qs := []) (ps := []) ⟨rfl, rfl⟩
      (ls := ([] : List (Level 0))) rfl
    simp only [Definition.constantDefinition, ht] at this
    exact this

/-- A name in scope uses no variable, in the mode `11ᵐ`. -/
theorem Name.usage_resolve {n : Name} {pre : File} {os : List Grade}
    (hos : os.length = pre.length) (hn : n.bytes ∈ Prelude.names ++ pre.map (·.name.bytes))
    (hb : n.toString ≠ "Bool") : Usage (pre.signature os) 𝟘ᶜ .oneOne n.resolve := by
  by_cases hp : n.bytes ∈ Prelude.names
  · obtain ⟨con, hc, he⟩ := Name.resolve_of_mem_names hp hb
    rw [he]
    match con, hc with
    | _, .head _ =>
      exact .ctor (Prelude.hasDataType_bool File.mem_signature_bool) List.mem_cons_self
        Prelude.bool_asMany.toAsMany (ts := .nil) .nil
    | _, .tail _ (.head _) =>
      exact .ctor (Prelude.hasDataType_bool File.mem_signature_bool)
        (List.mem_cons_of_mem _ List.mem_cons_self) Prelude.bool_asMany.toAsMany (ts := .nil) .nil
  · obtain ⟨j, hj, rfl, he⟩ :=
      Name.resolve_of_mem_file ((List.mem_append.1 hn).resolve_left hp) hp
    rw [he]
    exact .const (.constantDefinition (File.entry_mem_signature hj hos))
      (show Mode.oneOne ·ᵐ .oneOne = .oneOne by decide)

/-- A name in scope has the least ownership, `ωωᵖ`, which states nothing. -/
theorem Name.ownership_resolve {n : Name} {pre : File} {os : List Grade}
    (hos : os.length = pre.length) (hn : n.bytes ∈ Prelude.names ++ pre.map (·.name.bytes))
    (hb : n.toString ≠ "Bool") :
    Ownership (pre.signature os) (fun x : Var [] .var => nomatch x) .oneOne
      .unrestrictedUnrestricted n.resolve := by
  have hle : ∀ p : Grade, .unrestrictedUnrestricted ≤ p := by decide
  by_cases hp : n.bytes ∈ Prelude.names
  · obtain ⟨con, hc, he⟩ := Name.resolve_of_mem_names hp hb
    rw [he]
    match con, hc with
    | _, .head _ =>
      exact .sub (.ctor (Prelude.hasDataType_bool File.mem_signature_bool) List.mem_cons_self
        Prelude.bool_asMany.toAsMany (ts := .nil) .nil) (hle _)
    | _, .tail _ (.head _) =>
      exact .sub (.ctor (Prelude.hasDataType_bool File.mem_signature_bool)
        (List.mem_cons_of_mem _ List.mem_cons_self) Prelude.bool_asMany.toAsMany (ts := .nil)
        .nil) (hle _)
  · obtain ⟨j, hj, rfl, he⟩ :=
      Name.resolve_of_mem_file ((List.mem_append.1 hn).resolve_left hp) hp
    rw [he]
    exact .sub (.const (.constantDefinition (File.entry_mem_signature hj hos))) (hle _)

end SicFront
