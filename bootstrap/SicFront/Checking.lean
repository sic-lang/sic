module

public import SicFront.Refusal
public import SicFront.Soundness.Term
public import SicFront.Typing
import Sic.Core.Typing.Presuppositions
import SicFront.Checking.Typing
import SicFront.Soundness.Declaration
import SicFront.Soundness.Signature

/-!
# Checking of a file

This module defines the checker of a file of declarations and definitions, `File.check`, and proves
that it decides whether the file is well formed and its signature well formed, well used and well
owned at some ownership of each definition: `File.check_eq_ok_iff`.

The checker takes the items in order, and returns the first refusal: within an item, its name, then
the presence of constructors in a definition, then its type, then its body, then each constructor,
its name before its type; within a term, its scope, then its level, then its place; each at the
offset of the first byte of the name or the term in the printing of the file, the body for the
constructors of a definition.
Every term of a file is a name, applied to a level or not, so that the typing reduces to the
denotations of the names: a definition is well typed exactly when it is well formed, its type
denotes a declared type, and its body a constructor of this type or a constant of it.
The checker builds the derivations of an accepted file at the ownership `ωωᵖ` of each definition,
and refutes those of a refused file by the canonicity of the closed terms: a term of a declared type
is no type, and a term of no other declared type.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Typed Items

The checker decides, beside the conditions of the surface, the denotations of the type and the body
of each definition. -/

/-- The term `t` is a term of the declared type `A` below the items `above`: it stands for no
universe, and its name denotes a constructor of `A` or a constant of the type `A`. -/
def Term.IsTermOf (above : File) (A : Name) (t : Term) : Prop :=
  Prelude.universe? t = none ∧
    (above.denotation? t.name = some (.ctor A) ∨ above.denotation? t.name = some (.const A))

instance {above : File} {A : Name} {t : Term} : Decidable (t.IsTermOf above A) := by
  unfold Term.IsTermOf
  infer_instance

/-- The denotations of the terms of an item below the items `above`: the type of a definition
denotes a declared type, and its body is a term of it. -/
def Item.Typed (above : File) (item : Item) : Prop :=
  ¬item.IsDeclaration →
    above.denotation? item.type.name = some .type ∧ item.body.IsTermOf above item.type.name

/-! ## Well-Typed Items

An item is well typed in a signature when its entry satisfies the premises of the rules that add it
to the signature. -/

/-- The definition `d` below the items `above`, at the ownership `p`, is well formed, well used and
well owned in the signature `sig`: its type is a type of its sort and its body a term of its type,
its name is fresh, and its body uses no variable and has the ownership `p`. -/
def Item.WellTypedDefinition (sig : Signature) (above : File) (d : Item) (p : Grade) : Prop :=
  WfConstantDefinition sig (d.constantDefinition above p) ∧
    (∀ e ∈ sig, (d.constantDefinition above p).name ∉ e.names) ∧
    (∀ ι, Usage sig 𝟘ᶜ (d.constantDefinition above p).mode
      ((d.constantDefinition above p).body ι)) ∧
    ∀ ι, Ownership sig (fun x : Var [] .var => nomatch x) (d.constantDefinition above p).mode
      (d.constantDefinition above p).ownership ((d.constantDefinition above p).body ι)

/-- The item below the items `above`, at the ownership `p`, is well formed, well used and well
owned in the signature `sig`: the constructors of a declaration have distinct names and its name is
fresh, and a definition is well typed. -/
def Item.WellTyped (sig : Signature) (above : File) (p : Grade) (item : Item) : Prop :=
  if item.IsDeclaration then
    (item.constructors.map (·.name.toCore)).Nodup ∧ ∀ e ∈ sig, item.name.toCore ∉ e.names
  else item.WellTypedDefinition sig above p

/-- The signature with the entry of an item is well formed, well used and well owned exactly when
the signature is and the item is well typed in it. -/
theorem Item.wellFormed_cons_iff {sig : Signature} {above : File} {p : Grade} {item : Item} :
    (WfSig (item.entry above p :: sig) ∧ UsageSig (item.entry above p :: sig) ∧
        OwnershipSig (item.entry above p :: sig)) ↔
      (WfSig sig ∧ UsageSig sig ∧ OwnershipSig sig) ∧ item.WellTyped sig above p := by
  by_cases hd : item.IsDeclaration
  · simp only [Item.entry, Item.WellTyped, ite_eq_left hd]
    exact Item.wellFormed_typeDeclaration_cons_iff
  · simp only [Item.entry, Item.WellTyped, ite_eq_right hd]
    constructor
    · rintro ⟨hw, hu, ho⟩
      cases hw with | constantDefinition hw hf _ =>
      cases hu with | constantDefinition hu hu' =>
      cases ho with | constantDefinition ho ho' =>
      exact ⟨⟨presuppositions.wfConstantDefinition hw, hu, ho⟩, hw, hf, hu', ho'⟩
    · rintro ⟨⟨-, hu, ho⟩, hw, hf, hu', ho'⟩
      exact ⟨.constantDefinition hw hf fun _ _ h => (nomatch h), .constantDefinition hu hu',
        .constantDefinition ho ho'⟩

/-! ## Validation

The signature of a file is well formed, well used and well owned exactly when each item is well
typed in the items above it. -/

/-- The signature of a file is well formed, well used and well owned exactly when each of its
items is well typed in the signature of the items above it. -/
theorem File.wellFormed_iff_forall {file : File} {os : List Grade}
    (hos : os.length = file.length) :
    (WfSig (file.signature os) ∧ UsageSig (file.signature os) ∧
        OwnershipSig (file.signature os)) ↔
      ∀ i (hi : i < file.length),
        file[i].WellTyped (File.signature (file.take i) (os.take i)) (file.take i)
          (os[i]'(hos ▸ hi)) := by
  revert file os
  suffices ∀ n (file : File) (os : List Grade) (hos : os.length = file.length),
      file.length = n → ((WfSig (file.signature os) ∧ UsageSig (file.signature os) ∧
        OwnershipSig (file.signature os)) ↔
      ∀ i (hi : i < file.length),
        file[i].WellTyped (File.signature (file.take i) (os.take i)) (file.take i)
          (os[i]'(hos ▸ hi))) from
    fun file os hos => this _ file os hos rfl
  intro n
  induction n with
  | zero =>
    intro file os hos hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero (hos.trans hn)
    exact iff_of_true ⟨.empty, .empty, .empty⟩ nofun
  | succ n ih =>
    intro file os hos hn
    obtain ⟨file, d, rfl⟩ : ∃ file' d, file = file' ++ [d] :=
      ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_length_eq_add_one hn)).symm⟩
    obtain ⟨os, p, rfl⟩ : ∃ os' p, os = os' ++ [p] :=
      ⟨_, _, (List.dropLast_concat_getLast
        (List.ne_nil_of_length_eq_add_one (hos.trans hn))).symm⟩
    have hos' : os.length = file.length := by simpa using hos
    have hn' : file.length = n := by simpa using hn
    rw [File.signature_append d p hos', Item.wellFormed_cons_iff, ih file os hos' hn']
    have hleft {i : Nat} (hi : i < file.length) :
        (file ++ [d])[i].WellTyped (File.signature ((file ++ [d]).take i) ((os ++ [p]).take i))
            ((file ++ [d]).take i) ((os ++ [p])[i]'(by simp; omega)) ↔
          file[i].WellTyped (File.signature (file.take i) (os.take i)) (file.take i)
            (os[i]'(hos' ▸ hi)) := by
      simp only [List.getElem_append_left hi, List.getElem_append_left (hos' ▸ hi),
        List.take_append_of_le_length (Nat.le_of_lt hi),
        List.take_append_of_le_length (Nat.le_of_lt (hos' ▸ hi))]
    have hlast :
        (file ++ [d])[file.length].WellTyped
            (File.signature ((file ++ [d]).take file.length) ((os ++ [p]).take file.length))
            ((file ++ [d]).take file.length) ((os ++ [p])[file.length]'(by simp; omega)) ↔
          d.WellTyped (File.signature file os) file p := by
      simp [← hos']
    constructor
    · rintro ⟨h, hd⟩ i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hleft hi).2 (h i hi)
      · exact hlast.2 hd
    · intro h
      exact ⟨fun i hi => (hleft hi).1 (h i (by simp; omega)),
        hlast.1 (h _ (by simp))⟩

/-! ## Checker -/

/-- Nothing when `p` holds, and the refusal `refusal` otherwise. -/
def require (p : Prop) [Decidable p] (refusal : Refusal) : Except Refusal Unit :=
  if p then .ok () else .error refusal

/-- A requirement passes exactly when it holds. -/
theorem require_eq_ok_iff {p : Prop} [Decidable p] {refusal : Refusal} :
    require p refusal = .ok () ↔ p := by
  unfold require
  split <;> simp_all

/-- A sequence of two checks passes exactly when each passes. -/
theorem bind_eq_ok_iff {x : Except Refusal Unit} {f : Unit → Except Refusal Unit} :
    x >>= f = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x <;> simp [bind, Except.bind]

/-- Checks the term `t` at `offset` below the items `above`: refuses it unless its name is a name
of the prelude or introduced above, then unless it is applied to a level exactly when its name
needs one. -/
def Term.check (above : File) (offset : Nat) (t : Term) : Except Refusal Unit := do
  require (t.name.bytes ∈ Prelude.names ++ above.names) ⟨.notDefinedAbove t.name, offset⟩
  if Prelude.NeedsLevel t.name then
    require t.level.isSome ⟨.needsLevel t.name, offset⟩
  else
    require (t.level.isSome = false) ⟨.takesNoLevel t.name, offset⟩

/-- A term passes the checker exactly when it is well formed. -/
theorem Term.check_eq_ok_iff {above : File} {offset : Nat} {t : Term} :
    t.check above offset = .ok () ↔ t.WellFormed above := by
  simp only [Term.check, Term.WellFormed, bind_eq_ok_iff, require_eq_ok_iff]
  by_cases h : Prelude.NeedsLevel t.name <;> simp [h, require_eq_ok_iff]

/-- Refuses the name `n` at `offset` when it is a name of the prelude, introduced by the items
`above`, or among the names `earlier` of its item. -/
def Name.checkNew (above : File) (earlier : List (List UInt8)) (offset : Nat) (n : Name) :
    Except Refusal Unit := do
  require (n.bytes ∉ Prelude.names) ⟨.definedByPrelude n, offset⟩
  require (n.bytes ∉ above.names ++ earlier) ⟨.alreadyDefined n, offset⟩

/-- A name passes the checker exactly when it is new. -/
theorem Name.checkNew_eq_ok_iff {above : File} {earlier : List (List UInt8)} {offset : Nat}
    {n : Name} :
    n.checkNew above earlier offset = .ok () ↔
      n.bytes ∉ Prelude.names ++ above.names ∧ n.bytes ∉ earlier := by
  simp only [Name.checkNew, bind_eq_ok_iff, require_eq_ok_iff, List.mem_append, not_or, and_assoc]

/-- Checks a constructor printed at `offset` of a declaration of the name `D`, below the items
`above` and after the names `earlier` of its declaration: its name, then its type.
The name starts 4 bytes after the start of the line, after `  | `, and the type 3 bytes after the
name, after ` : `, as `Constructor.print` lays them out. -/
def Constructor.check (above : File) (D : Name) (earlier : List (List UInt8)) (offset : Nat)
    (c : Constructor) : Except Refusal Unit := do
  c.name.checkNew above earlier (offset + 4)
  require (c.type = { name := D, level := none })
    ⟨.notTheDeclaredType c.type D, offset + 4 + c.name.bytes.length + 3⟩

/-- Checks the constructors `cs` printed from `offset` on, of a declaration of the name `D`, below
the items `above` and after the names `earlier` of its declaration, and returns the first
refusal. -/
def Constructor.checkAll (above : File) (D : Name) :
    List (List UInt8) → Nat → List Constructor → Except Refusal Unit
  | _, _, [] => .ok ()
  | earlier, offset, c :: cs => do
    c.check above D earlier offset
    Constructor.checkAll above D (earlier ++ [c.name.bytes]) (offset + c.print.length) cs

/-- Constructors pass the checker exactly when their names are new, distinct and not among the
names `earlier`, and their types are the declared name. -/
theorem Constructor.checkAll_eq_ok_iff {above : File} {D : Name} {earlier : List (List UInt8)}
    {offset : Nat} {cs : List Constructor} :
    Constructor.checkAll above D earlier offset cs = .ok () ↔
      (∀ c ∈ cs, c.name.bytes ∉ Prelude.names ++ above.names ∧ c.name.bytes ∉ earlier ∧
        c.type = { name := D, level := none }) ∧ (cs.map (·.name.bytes)).Nodup := by
  induction cs generalizing earlier offset with
  | nil => simp [Constructor.checkAll]
  | cons c cs ih =>
    simp only [Constructor.checkAll, Constructor.check, bind_eq_ok_iff, require_eq_ok_iff,
      Name.checkNew_eq_ok_iff, ih, List.forall_mem_cons, List.map_cons, List.nodup_cons,
      List.mem_append, List.mem_singleton, List.mem_map, not_or, not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨hp, he⟩, ht⟩, hcs, hn⟩
      exact ⟨⟨⟨hp, he, ht⟩, fun c' hc' => ⟨(hcs c' hc').1, (hcs c' hc').2.1.1,
        (hcs c' hc').2.2⟩⟩, fun c' hc' h => (hcs c' hc').2.1.2 h, hn⟩
    · rintro ⟨⟨⟨hp, he, ht⟩, hcs⟩, hc, hn⟩
      exact ⟨⟨⟨hp, he⟩, ht⟩, fun c' hc' => ⟨(hcs c' hc').1, ⟨(hcs c' hc').2.1,
        fun h => hc c' hc' h⟩, (hcs c' hc').2.2⟩, hn⟩

/-- Checks an item printed at `offset`, below the items `above`, and returns the first refusal: its
name; its constructors, which a definition does not have; its type, its scope and level before its
place; its body, in the same order; then the constructors of a declaration.
The type starts 3 bytes after the name, after ` : `, the body 4 bytes after the type, after ` := `,
and the first constructor 1 byte after the body, after the line feed, as `Item.print` lays them
out. -/
def Item.check (above : File) (offset : Nat) (item : Item) : Except Refusal Unit := do
  let typeOffset := offset + item.name.bytes.length + 3
  let bodyOffset := typeOffset + item.type.print.length + 4
  item.name.checkNew above [] offset
  require (item.IsDeclaration ∨ item.constructors = [])
    ⟨.constructorsWithoutData item.body, bodyOffset⟩
  item.type.check above typeOffset
  if item.IsDeclaration then
    require (Prelude.universe? item.type).isSome ⟨.notASort item.type, typeOffset⟩
    item.body.check above bodyOffset
    Constructor.checkAll above item.name [item.name.bytes] (bodyOffset + item.body.print.length + 1)
      item.constructors
  else
    require (Prelude.universe? item.type = none) ⟨.notADataType item.type, typeOffset⟩
    require (item.type.name ≠ Prelude.data ∧ above.denotation? item.type.name = some .type)
      ⟨.notAType item.type, typeOffset⟩
    item.body.check above bodyOffset
    require (item.body.IsTermOf above item.type.name)
      ⟨.notATermOfType item.body item.type, bodyOffset⟩

/-- The body of a declaration is well formed exactly when it has no level. -/
theorem Item.IsDeclaration.wellFormed_body_iff {above : File} {item : Item}
    (hd : item.IsDeclaration) : item.body.WellFormed above ↔ item.body.level = none := by
  have hl : ¬Prelude.NeedsLevel item.body.name := by rw [hd]; exact Prelude.not_needsLevel_data
  have hmem := List.mem_append_left above.names (Prelude.mem_names_iff.2 (.inr hd))
  simp only [Term.WellFormed, hmem, hl, true_and, iff_false, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- An item passes the checker exactly when it is well formed and typed. -/
theorem Item.check_eq_ok_iff {above : File} {offset : Nat} {item : Item} :
    item.check above offset = .ok () ↔ item.WellFormed above ∧ item.Typed above := by
  by_cases hd : item.IsDeclaration
  · simp only [Item.check, hd, ↓reduceIte, true_or, not_true_eq_false, false_implies,
      bind_eq_ok_iff, Name.checkNew_eq_ok_iff, Term.check_eq_ok_iff,
      Item.IsDeclaration.wellFormed_body_iff hd, require_eq_ok_iff, Constructor.checkAll_eq_ok_iff,
      Item.WellFormed, Item.Typed, Item.names, List.forall_mem_cons, List.map_cons,
      List.nodup_cons, List.mem_map, List.not_mem_nil, not_false_eq_true, and_true, true_and,
      List.mem_singleton, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.map_map,
      Function.comp_def]
    constructor
    · rintro ⟨hn, hs, hu, hb, hcs, hnd⟩
      exact ⟨⟨hn, fun c hc => (hcs c hc).1⟩, ⟨fun ⟨c, hc, he⟩ => (hcs c hc).2.1 he, hnd⟩, hs,
        hb, hu, fun c hc => (hcs c hc).2.2⟩
    · rintro ⟨⟨hn, hcs⟩, ⟨hc, hnd⟩, hs, hb, hu, hct⟩
      exact ⟨hn, hs, hu, hb, fun c h => ⟨hcs c h, fun he => hc ⟨c, h, he⟩, hct c h⟩, hnd⟩
  · simp only [Item.check, hd, ↓reduceIte, false_or, not_false_eq_true, true_implies,
      bind_eq_ok_iff, Name.checkNew_eq_ok_iff, Term.check_eq_ok_iff, require_eq_ok_iff,
      Item.WellFormed, Item.Typed, Item.names, List.not_mem_nil, and_true]
    constructor
    · rintro ⟨hn, hc, ht, hu, ⟨hdt, hty⟩, hb, hbt⟩
      simpa [hc, ht, hb, hu, hdt, hty, hbt] using hn
    · rintro ⟨⟨hn, -, ht, hb, hc, hu, hdt⟩, hty, hbt⟩
      exact ⟨hn _ List.mem_cons_self, hc, ht, hu, ⟨hdt, hty⟩, hb, hbt⟩

/-- Checks the items `file` from `offset` on, below the items `above`, and returns the first
refusal. -/
def File.checkFrom (above : File) (offset : Nat) : File → Except Refusal Unit
  | [] => .ok ()
  | item :: file => do
    item.check above offset
    File.checkFrom (above ++ [item]) (offset + item.print.length) file

/-- Checks a file: nothing when it is well formed and its signature well formed, well used and
well owned, the first refusal otherwise. -/
def File.check (file : File) : Except Refusal Unit :=
  File.checkFrom [] 0 file

/-- The items `file`, below the items `above`, pass the checker exactly when each is well formed
and typed below the items above it. -/
theorem File.checkFrom_eq_ok_iff {above : File} {offset : Nat} {file : File} :
    File.checkFrom above offset file = .ok () ↔
      ∀ i (hi : i < file.length),
        file[i].WellFormed (above ++ file.take i) ∧ file[i].Typed (above ++ file.take i) := by
  induction file generalizing above offset with
  | nil => exact iff_of_true rfl nofun
  | cons item file ih =>
    rw [File.checkFrom, bind_eq_ok_iff, Item.check_eq_ok_iff, ih]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i) hi
      · simpa using h₀
      · simpa using h i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by simp)
        simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at this
        exact this
      · have := h (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        simpa using this

/-- A file passes the checker exactly when each item is well formed and typed below the items
above it. -/
theorem File.check_eq_ok_iff_forall {file : File} :
    file.check = .ok () ↔
      ∀ i (hi : i < file.length), file[i].WellFormed (file.take i) ∧ file[i].Typed (file.take i) :=
  by simp only [File.check, File.checkFrom_eq_ok_iff, List.nil_append]

/-! ## Decision -/

/-- A term that is well formed, stands for no universe and is not `data` has a denotation below
items whose definitions are typed. -/
theorem Term.isSome_denotation? {above : File} (htyped : above.DefinitionsTyped) {t : Term}
    (hw : t.WellFormed above) (hu : Prelude.universe? t = none) (hd : t.name ≠ Prelude.data) :
    (above.denotation? t.name).isSome := by
  refine (File.isSome_denotation?_iff fun item hi hdef => ?_).2 ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    exact (htyped j hj hdef).1
  · rcases List.mem_append.1 hw.1 with h | h
    · have hl := (Prelude.mem_names_iff.1 h).resolve_right hd
      have := Prelude.isSome_universe?_iff.2 ⟨hl, hw.2.2 hl⟩
      simp [hu] at this
    · exact h

/-- The definitions of the first items of a file are typed when these items are. -/
theorem File.definitionsTyped_take {file : File} {n : Nat}
    (h : ∀ j (hj : j < file.length), j < n →
      file[j].WellFormed (file.take j) ∧ file[j].Typed (file.take j)) :
    File.DefinitionsTyped (file.take n) := by
  intro j hj hd
  simp only [List.length_take] at hj
  simp only [List.getElem_take] at hd ⊢
  have ⟨hw, ht⟩ := h j (by omega) (by omega)
  obtain ⟨-, -, -, hw⟩ := hw
  rw [ite_eq_right hd] at hw
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨hw.2.1, hw.2.2.1, (ht hd).1⟩

/-- An item that is well formed and typed below a file whose definitions are typed, in a
well-formed signature of this file, is well typed in it at the ownership `ωωᵖ`. -/
theorem Item.wellTyped_of_check {pre : File} {os : List Grade} {item : Item}
    (hos : os.length = pre.length) (hsig : WfSig (pre.signature os))
    (htyped : pre.DefinitionsTyped) (hw : item.WellFormed pre) (ht : item.Typed pre) :
    item.WellTyped (pre.signature os) pre .unrestrictedUnrestricted := by
  obtain ⟨hn, hnd, -, hw⟩ := hw
  have hfresh := File.fresh hos fun h => hn item.name List.mem_cons_self (List.mem_append_right _ h)
  by_cases hd : item.IsDeclaration
  · rw [Item.WellTyped, ite_eq_left hd]
    refine ⟨?_, hfresh⟩
    have h₁ : (item.constructors.map (·.name.bytes)).Nodup := by
      simpa [Item.names, Function.comp_def] using (List.nodup_cons.1 hnd).2
    rw [List.Nodup, List.pairwise_map] at h₁ ⊢
    exact h₁.imp fun hne he => hne (congrArg Name.bytes (Name.toCore_injective he))
  · rw [Item.WellTyped, ite_eq_right hd]
    rw [ite_eq_right hd] at hw
    obtain ⟨-, -, hut, -⟩ := hw
    obtain ⟨hty, hub, hbody⟩ := ht hd
    obtain ⟨d₂, -, hn₂, he₂, hA⟩ := Term.hasType_toCore_type hos hsig hut hty
    obtain ⟨d₁, -, hn₁, hb⟩ := Term.hasType_toCore_term hos hsig htyped hub hbody
    refine ⟨.intro (fun _ => hA) (fun _ => ?_), hfresh,
      fun _ => Term.usage_toCore hos hub hbody, fun _ => Term.ownership_toCore hos hub hbody⟩
    show HasType _ _ (item.body.toCore pre) (item.type.toCore pre)
    rw [he₂, hn₂, ← hn₁]
    exact hb

/-- The name of a well-formed term other than `data` that stands for no universe denotes a declared
type when the term stands for a type, in the signature of a file whose definitions are typed: by the
canonicity of the closed terms, a term of a declared type is no type. -/
theorem Term.denotation?_eq_type {pre : File} {os : List Grade} (hos : os.length = pre.length)
    (hsig : WfSig (pre.signature os)) (htyped : pre.DefinitionsTyped) {t : Term}
    (hw : t.WellFormed pre) (hu : Prelude.universe? t = none) (hd : t.name ≠ Prelude.data)
    {κ : Universe 0}
    (hκ : HasType (pre.signature os) .empty (t.toCore pre) (.sort κ)) :
    pre.denotation? t.name = some .type := by
  have hsome := Term.isSome_denotation? htyped hw hu hd
  cases hden : pre.denotation? t.name with
  | none => simp [hden] at hsome
  | some x =>
    cases x with
    | type => rfl
    | ctor D =>
      obtain ⟨d₁, hd₁, -, hb⟩ := Term.hasType_toCore_term hos hsig htyped hu (.inl hden)
      exact (File.not_hasType_inst_sort hos hd₁ hb hκ).elim
    | const D =>
      obtain ⟨d₁, hd₁, -, hb⟩ := Term.hasType_toCore_term hos hsig htyped hu (.inr hden)
      exact (File.not_hasType_inst_sort hos hd₁ hb hκ).elim

/-- An item that is well formed and well typed below a file whose definitions are typed is typed:
by the canonicity of the closed terms, a term of a declared type is no type, and a term of no other
declared type. -/
theorem Item.typed_of_wellTyped {pre : File} {os : List Grade} {item : Item} {p : Grade}
    (hos : os.length = pre.length) (htyped : pre.DefinitionsTyped) (hw : item.WellFormed pre)
    (hwt : item.WellTyped (pre.signature os) pre p) : item.Typed pre := by
  intro hd
  obtain ⟨-, -, hwA, hw⟩ := hw
  rw [ite_eq_right hd] at hw
  obtain ⟨hwb, -, hut, hdt⟩ := hw
  rw [Item.WellTyped, ite_eq_right hd] at hwt
  have hsig := presuppositions.wfConstantDefinition hwt.1
  obtain ⟨hA, ht⟩ := hwt.1
  have hA : HasType _ _ (item.type.toCore pre) _ := hA ⟨Fin.elim0, Fin.elim0⟩
  have ht : HasType _ _ (item.body.toCore pre) (item.type.toCore pre) := ht ⟨Fin.elim0, Fin.elim0⟩
  have hty := Term.denotation?_eq_type hos hsig htyped hwA hut hdt hA
  obtain ⟨d₂, hd₂, hn₂, he₂, -⟩ := Term.hasType_toCore_type hos hsig hut hty
  rw [he₂] at ht
  refine ⟨hty, ?_⟩
  cases hub : Prelude.universe? item.body with
  | some κ =>
    have hκ : item.body.toCore pre = .sort ⟨.type, .zero⟩ := by
      simp [Term.toCore, hub, Prelude.universe?_eq_some hub]
    rw [hκ] at ht
    exact (File.not_hasType_inst_sort hos hd₂ ht (.univ (.empty hsig))).elim
  | none =>
    have hsome := Term.isSome_denotation? htyped hwb hub hd
    cases hden : pre.denotation? item.body.name with
    | none => simp [hden] at hsome
    | some x =>
      cases x with
      | type =>
        obtain ⟨-, -, -, -, hκ⟩ := Term.hasType_toCore_type hos hsig hub hden
        exact (File.not_hasType_inst_sort hos hd₂ ht hκ).elim
      | ctor D =>
        obtain ⟨d₁, hd₁, rfl, hb⟩ := Term.hasType_toCore_term hos hsig htyped hub (.inl hden)
        have := File.name_eq_of_hasType hos hsig hd₁ hd₂ hb ht
        exact ⟨hub, .inl (by rw [hden, this, hn₂])⟩
      | const D =>
        obtain ⟨d₁, hd₁, rfl, hb⟩ := Term.hasType_toCore_term hos hsig htyped hub (.inr hden)
        have := File.name_eq_of_hasType hos hsig hd₁ hd₂ hb ht
        exact ⟨hub, .inr (by rw [hden, this, hn₂])⟩

/-- The checker decides whether a file is well formed and its signature well formed, well used and
well owned at some ownership of each definition. -/
theorem File.check_eq_ok_iff {file : File} :
    file.check = .ok () ↔
      ∃ os : List Grade, os.length = file.length ∧ file.WellFormed ∧ WfSig (file.signature os) ∧
        UsageSig (file.signature os) ∧ OwnershipSig (file.signature os) := by
  rw [File.check_eq_ok_iff_forall]
  constructor
  · intro h
    let os := List.replicate file.length Grade.unrestrictedUnrestricted
    have hos : os.length = file.length := List.length_replicate
    have hwf : ∀ n ≤ file.length, WfSig (File.signature (file.take n) (os.take n)) ∧
        UsageSig (File.signature (file.take n) (os.take n)) ∧
        OwnershipSig (File.signature (file.take n) (os.take n)) := by
      intro n hn
      induction n with
      | zero => exact ⟨.empty, .empty, .empty⟩
      | succ n ih =>
        have hn' : n < file.length := by omega
        have hos' : (os.take n).length = (file.take n).length := by simp [hos]
        rw [List.take_succ_eq_append_getElem hn', List.take_succ_eq_append_getElem (hos ▸ hn'),
          File.signature_append _ _ hos', Item.wellFormed_cons_iff]
        obtain ⟨hw, ht⟩ := h n hn'
        have hp : os[n]'(hos ▸ hn') = .unrestrictedUnrestricted := List.getElem_replicate _
        exact ⟨ih (by omega), hp ▸ Item.wellTyped_of_check hos' (ih (by omega)).1
          (File.definitionsTyped_take fun j hj _ => h j hj) hw ht⟩
    have := hwf _ (Nat.le_refl _)
    rw [List.take_length, ← hos, List.take_length] at this
    exact ⟨os, hos, fun i hi => (h i hi).1, this⟩
  · rintro ⟨os, hos, hw, hwf⟩
    have hwt := (File.wellFormed_iff_forall hos).1 hwf
    have htyped : ∀ n, ∀ j (hj : j < file.length), j < n →
        file[j].WellFormed (file.take j) ∧ file[j].Typed (file.take j) := by
      intro n
      induction n with
      | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro j hj hjn
        if hjn' : j < n then exact ih j hj hjn' else
        have hos' : (os.take j).length = (file.take j).length := by simp [hos]
        exact ⟨hw j hj, Item.typed_of_wellTyped hos'
          (File.definitionsTyped_take fun k hk hkj => ih k hk (by omega)) (hw j hj) (hwt j hj)⟩
    exact fun i hi => htyped (i + 1) i hi (by omega)

end SicFront
