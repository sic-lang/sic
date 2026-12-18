module

public import SicFront.Refusal
public import SicFront.Translation
import Sic.Core.Typing.Presuppositions
import SicFront.Checking.Signature
import SicFront.Checking.Typing

/-!
# Checking of a file

This module defines the checker of a file of definitions, `File.check`, and proves that it decides
whether the file is well scoped and its signature well formed, well used and well owned at some
ownership of each definition: `File.check_eq_ok_iff`.

The checker takes the definitions in order, and returns the first refusal: within a definition, the
defined name, then the type, its scoping before its typing, then the body, its scoping before its
typing against the type, each at the offset of the first byte of its name in the printing of the
file.
Every term of a file is a name, so that the typing reduces to the names: a definition is well typed
exactly when it is well scoped, its type is `Bool` and its body is not, every other name in scope
being a constructor of `Bool` or a constant above, whose type is `Bool`.
The checker builds the derivations of an accepted file at the ownership `ωωᵖ` of each definition,
and refutes those of a refused file by the canonicity of the closed terms: a term of `Bool` is no
type.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Well-Typed Definitions

A definition is well typed in a signature when its constant definition satisfies the premises of
the rules `WfSig.constantDefinition`, `UsageSig.constantDefinition` and
`OwnershipSig.constantDefinition`, which add it to the signature. -/

/-- The definition `d` at the ownership `p` is well formed, well used and well owned in the
signature `sig`: its type is a type of its sort and its body a term of its type, its name is fresh,
and its body uses no variable and has the ownership `p`. -/
def Definition.WellTyped (sig : Signature) (d : Definition) (p : Grade) : Prop :=
  WfConstantDefinition sig (d.constantDefinition p) ∧
    (∀ e ∈ sig, (d.constantDefinition p).name ∉ e.names) ∧
    (∀ ι, Usage sig 𝟘ᶜ (d.constantDefinition p).mode ((d.constantDefinition p).body ι)) ∧
    ∀ ι, Ownership sig (fun x : Var [] .var => nomatch x) (d.constantDefinition p).mode
      (d.constantDefinition p).ownership ((d.constantDefinition p).body ι)

/-- The signature with the entry of a definition is well formed, well used and well owned exactly
when the signature is and the definition is well typed in it. -/
theorem Definition.wellFormed_cons_iff {sig : Signature} {d : Definition} {p : Grade} :
    (WfSig (d.entry p :: sig) ∧ UsageSig (d.entry p :: sig) ∧ OwnershipSig (d.entry p :: sig)) ↔
      (WfSig sig ∧ UsageSig sig ∧ OwnershipSig sig) ∧ d.WellTyped sig p := by
  constructor
  · rintro ⟨hw, hu, ho⟩
    cases hw with | constantDefinition hw hf =>
    cases hu with | constantDefinition hu hu' =>
    cases ho with | constantDefinition ho ho' =>
    exact ⟨⟨presuppositions.wfConstantDefinition hw, hu, ho⟩, hw, hf, hu', ho'⟩
  · rintro ⟨⟨-, hu, ho⟩, hw, hf, hu', ho'⟩
    exact ⟨.constantDefinition hw hf, .constantDefinition hu hu', .constantDefinition ho ho'⟩

/-! ## Validation

The signature of a file is well formed, well used and well owned exactly when each definition is
well typed in the prelude and the definitions above it. -/

/-- The signature of a file is well formed, well used and well owned exactly when each of its
definitions is well typed in the prelude and the definitions above it. -/
theorem File.wellFormed_iff_forall {file : File} {os : List Grade}
    (hos : os.length = file.length) :
    (WfSig (file.signature os) ∧ UsageSig (file.signature os) ∧
        OwnershipSig (file.signature os)) ↔
      ∀ i (hi : i < file.length),
        file[i].WellTyped (File.signature (file.take i) (os.take i)) (os[i]'(hos ▸ hi)) := by
  revert file os
  suffices ∀ n (file : File) (os : List Grade) (hos : os.length = file.length),
      file.length = n → ((WfSig (file.signature os) ∧ UsageSig (file.signature os) ∧
        OwnershipSig (file.signature os)) ↔
      ∀ i (hi : i < file.length),
        file[i].WellTyped (File.signature (file.take i) (os.take i)) (os[i]'(hos ▸ hi))) from
    fun file os hos => this _ file os hos rfl
  intro n
  induction n with
  | zero =>
    intro file os hos hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl := List.eq_nil_of_length_eq_zero (hos.trans hn)
    exact iff_of_true ⟨Prelude.wfSig, Prelude.usageSig, Prelude.ownershipSig⟩ nofun
  | succ n ih =>
    intro file os hos hn
    obtain ⟨file, d, rfl⟩ : ∃ file' d, file = file' ++ [d] :=
      ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_length_eq_add_one hn)).symm⟩
    obtain ⟨os, p, rfl⟩ : ∃ os' p, os = os' ++ [p] :=
      ⟨_, _, (List.dropLast_concat_getLast
        (List.ne_nil_of_length_eq_add_one (hos.trans hn))).symm⟩
    have hos' : os.length = file.length := by simpa using hos
    have hn' : file.length = n := by simpa using hn
    rw [File.signature_append d p hos', Definition.wellFormed_cons_iff, ih file os hos' hn']
    have hleft {i : Nat} (hi : i < file.length) :
        (file ++ [d])[i].WellTyped (File.signature ((file ++ [d]).take i) ((os ++ [p]).take i))
            ((os ++ [p])[i]'(by simp; omega)) ↔
          file[i].WellTyped (File.signature (file.take i) (os.take i)) (os[i]'(hos' ▸ hi)) := by
      simp only [List.getElem_append_left hi, List.getElem_append_left (hos' ▸ hi),
        List.take_append_of_le_length (Nat.le_of_lt hi),
        List.take_append_of_le_length (Nat.le_of_lt (hos' ▸ hi))]
    have hlast :
        (file ++ [d])[file.length].WellTyped
            (File.signature ((file ++ [d]).take file.length) ((os ++ [p]).take file.length))
            ((os ++ [p])[file.length]'(by simp; omega)) ↔
          d.WellTyped (File.signature file os) p := by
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

/-- Refuses the name `n` at `offset` unless the prelude or a definition above, whose names are
`above`, defines it. -/
def Name.checkScope (above : List (List UInt8)) (offset : Nat) (n : Name) :
    Except Refusal Unit :=
  if n.bytes ∈ Prelude.names ++ above then .ok () else .error ⟨.notDefinedAbove n, offset⟩

/-- Checks a definition printed at `offset`, below the definitions whose names are `above`: its
defined name, then its type, its scoping before its typing, then its body, its scoping before its
typing against the type, and returns the first refusal.
The type starts 3 bytes after the defined name, after ` : `, and the body 4 bytes after the type,
after ` := `, as `Definition.print` lays them out. -/
def Definition.check (above : List (List UInt8)) (offset : Nat) (d : Definition) :
    Except Refusal Unit := do
  if d.name.bytes ∈ Prelude.names then throw ⟨.definedByPrelude d.name, offset⟩
  if d.name.bytes ∈ above then throw ⟨.alreadyDefined d.name, offset⟩
  let typeOffset := offset + d.name.bytes.length + 3
  d.type.checkScope above typeOffset
  if d.type.toString ≠ "Bool" then throw ⟨.notAType d.type, typeOffset⟩
  let bodyOffset := typeOffset + d.type.bytes.length + 4
  d.body.checkScope above bodyOffset
  if d.body.toString = "Bool" then throw ⟨.notATermOfType d.body d.type, bodyOffset⟩

/-- A definition passes the checker exactly when it is well scoped, its type is `Bool` and its
body is not. -/
theorem Definition.check_eq_ok_iff {above : List (List UInt8)} {offset : Nat} {d : Definition} :
    d.check above offset = .ok () ↔
      d.WellScoped above ∧ d.type.toString = "Bool" ∧ d.body.toString ≠ "Bool" := by
  simp only [Definition.check, Name.checkScope, Definition.WellScoped, List.mem_append]
  by_cases h₁ : d.name.bytes ∈ Prelude.names <;>
  by_cases h₂ : d.name.bytes ∈ above <;>
  by_cases h₃ : d.type.bytes ∈ Prelude.names ∨ d.type.bytes ∈ above <;>
  by_cases h₄ : d.type.toString = "Bool" <;>
  by_cases h₅ : d.body.bytes ∈ Prelude.names ∨ d.body.bytes ∈ above <;>
  by_cases h₆ : d.body.toString = "Bool" <;>
  simp [h₁, h₂, h₃, h₄, h₅, h₆, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
    Except.pure]

/-- Checks the definitions `file` from `offset` on, below the definitions whose names are `above`,
and returns the first refusal. -/
def File.checkFrom (above : List (List UInt8)) (offset : Nat) : File → Except Refusal Unit
  | [] => .ok ()
  | d :: file => do
    d.check above offset
    File.checkFrom (above ++ [d.name.bytes]) (offset + d.print.length) file

/-- Checks a file: nothing when it is well scoped and its signature well formed, well used and
well owned, the first refusal otherwise. -/
def File.check (file : File) : Except Refusal Unit :=
  File.checkFrom [] 0 file

/-- The definitions `file`, below the definitions whose names are `above`, pass the checker
exactly when each passes it below the definitions above it. -/
theorem File.checkFrom_eq_ok_iff {above : List (List UInt8)} {offset : Nat} {file : File} :
    File.checkFrom above offset file = .ok () ↔
      ∀ i (hi : i < file.length),
        let d := file[i]; let above' := above ++ (file.take i).map (·.name.bytes)
        d.WellScoped above' ∧ d.type.toString = "Bool" ∧ d.body.toString ≠ "Bool" := by
  induction file generalizing above offset with
  | nil => exact iff_of_true rfl nofun
  | cons d file ih =>
    have hbind : File.checkFrom above offset (d :: file) = .ok () ↔
        d.check above offset = .ok () ∧
          File.checkFrom (above ++ [d.name.bytes]) (offset + d.print.length) file = .ok () := by
      simp only [File.checkFrom, bind, Except.bind]
      split <;> simp_all
    rw [hbind, Definition.check_eq_ok_iff, ih]
    constructor
    · rintro ⟨h₀, h⟩ (_ | i) hi
      · simpa using h₀
      · simpa using h i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by simp)
        simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero] at this
        exact this
      · have := h (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        simpa using this

/-- A file passes the checker exactly when each definition passes it below the definitions above
it. -/
theorem File.check_eq_ok_iff_forall {file : File} :
    file.check = .ok () ↔
      ∀ i (hi : i < file.length),
        let d := file[i]; let above := (file.take i).map (·.name.bytes)
        d.WellScoped above ∧ d.type.toString = "Bool" ∧ d.body.toString ≠ "Bool" := by
  simp only [File.check, File.checkFrom_eq_ok_iff, List.nil_append]

/-! ## Decision -/

/-- A definition that passes the checker below a file whose types are all `Bool`, in a well-formed
signature of this file, is well typed in it at the ownership `ωωᵖ`. -/
theorem Definition.wellTyped_of_check {pre : File} {os : List Grade} {d : Definition}
    (hos : os.length = pre.length) (hsig : WfSig (pre.signature os))
    (htypes : ∀ d' ∈ pre, d'.type.toString = "Bool")
    (hs : d.WellScoped (pre.map (·.name.bytes))) (ht : d.type.toString = "Bool")
    (hb : d.body.toString ≠ "Bool") :
    d.WellTyped (pre.signature os) .unrestrictedUnrestricted := by
  have htr := Name.resolve_of_toString_eq ht
  refine ⟨.intro (fun _ => ?_) (fun _ => ?_), fun e he hn => ?_, fun _ => ?_, fun _ => ?_⟩
  · simp only [Definition.constantDefinition, htr]
    exact Prelude.hasType_bool hsig File.mem_signature_bool
  · simp only [Definition.constantDefinition, htr]
    exact Name.hasType_resolve hos hsig htypes hs.2.2 hb
  · rcases File.mem_signature.1 he with he | ⟨dp, hdp, rfl⟩
    · obtain rfl := List.mem_singleton.1 he
      have h : d.name.toCore = Prelude.boolType.name := List.mem_singleton.1 hn
      exact hs.1 (List.mem_append_left _ (Prelude.mem_names_iff.2 (h ▸ List.mem_cons_self)))
    · have h : d.name = dp.1.name := Name.toCore_injective (List.mem_singleton.1 hn)
      exact hs.1 (List.mem_append_right _
        (h ▸ List.mem_map_of_mem (f := (·.name.bytes)) (List.of_mem_zip hdp).1))
  · exact Name.usage_resolve hos hs.2.2 hb
  · exact Name.ownership_resolve hos hs.2.2 hb

/-- A well-scoped definition that is well typed below a file whose types are all `Bool` has the
type `Bool` and another body, by the canonicity of the closed terms: a term of `Bool` is no type. -/
theorem Definition.check_of_wellTyped {pre : File} {os : List Grade} {d : Definition} {p : Grade}
    (hos : os.length = pre.length) (htypes : ∀ d' ∈ pre, d'.type.toString = "Bool")
    (hs : d.WellScoped (pre.map (·.name.bytes))) (hw : d.WellTyped (pre.signature os) p) :
    d.type.toString = "Bool" ∧ d.body.toString ≠ "Bool" := by
  have hsig := presuppositions.wfConstantDefinition hw.1
  obtain ⟨hA, ht⟩ := hw.1
  have hty : d.type.toString = "Bool" := by
    if h : d.type.toString = "Bool" then exact h else
    exact (Prelude.not_hasType_bool_sort (Name.hasType_resolve hos hsig htypes hs.2.1 h)
      (hA ⟨Fin.elim0, Fin.elim0⟩)).elim
  refine ⟨hty, fun hb => ?_⟩
  have ht := ht ⟨Fin.elim0, Fin.elim0⟩
  simp only [Definition.constantDefinition, Name.resolve_of_toString_eq hty,
    Name.resolve_of_toString_eq hb] at ht
  exact Prelude.not_hasType_bool_sort ht (Prelude.hasType_bool hsig File.mem_signature_bool)

/-- The types of the first `n` definitions of a file are `Bool` when the type of each of them is. -/
theorem File.types_take {file : File} {n : Nat}
    (h : ∀ j (hj : j < file.length), j < n → file[j].type.toString = "Bool") :
    ∀ d ∈ file.take n, d.type.toString = "Bool" := fun d hd => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  simp only [List.length_take] at hj
  rw [List.getElem_take]
  exact h j (by omega) (by omega)

/-- The checker decides whether a file is well scoped and its signature well formed, well used and
well owned at some ownership of each definition. -/
theorem File.check_eq_ok_iff {file : File} :
    file.check = .ok () ↔
      ∃ os : List Grade, os.length = file.length ∧ file.WellScoped ∧ WfSig (file.signature os) ∧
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
      | zero => exact ⟨Prelude.wfSig, Prelude.usageSig, Prelude.ownershipSig⟩
      | succ n ih =>
        have hn' : n < file.length := by omega
        have hos' : (os.take n).length = (file.take n).length := by simp [hos]
        rw [List.take_succ_eq_append_getElem hn', List.take_succ_eq_append_getElem (hos ▸ hn'),
          File.signature_append _ _ hos', Definition.wellFormed_cons_iff]
        obtain ⟨hs, ht, hb⟩ := h n hn'
        have hp : os[n]'(hos ▸ hn') = .unrestrictedUnrestricted := List.getElem_replicate _
        refine ⟨ih (by omega), hp ▸ Definition.wellTyped_of_check hos' (ih (by omega)).1 ?_ hs
          ht hb⟩
        exact File.types_take fun j hj _ => (h j hj).2.1
    have := hwf _ (Nat.le_refl _)
    rw [List.take_length, ← hos, List.take_length] at this
    exact ⟨os, hos, fun i hi => (h i hi).1, this⟩
  · rintro ⟨os, hos, hs, hwf⟩
    have hw := (File.wellFormed_iff_forall hos).1 hwf
    have htypes : ∀ n, ∀ j (hj : j < file.length), j < n → file[j].type.toString = "Bool" := by
      intro n
      induction n with
      | zero => intro _ _ h; omega
      | succ n ih =>
        intro j hj hjn
        if hjn' : j < n then exact ih j hj hjn' else
        have hos' : (os.take j).length = (file.take j).length := by simp [hos]
        exact (Definition.check_of_wellTyped hos'
          (File.types_take fun k hk hkj => ih k hk (by omega)) (hs j hj) (hw j hj)).1
    exact fun i hi => ⟨hs i hi, Definition.check_of_wellTyped (by simp [hos])
      (File.types_take fun j hj h => htypes i j hj h) (hs i hi) (hw i hi)⟩

end SicFront
