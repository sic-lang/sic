module

public import SicFront.Translation

/-!
# Signature of a file

This module supports `SicFront/Checking.lean` with the structure of the signature of a file: the
entry of its last item first, the entries of its items, which introduce names of the items alone,
and no constant declaration.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The signature of items with a last item is the entry of this item, then the signature of the
items above it. -/
theorem File.signatureFrom_append {above : File} {sig : Signature} {file : File} {os : List Grade}
    (item : Item) (p : Grade) (hos : os.length = file.length) :
    File.signatureFrom above sig (file ++ [item]) (os ++ [p]) =
      item.entry (above ++ file) p :: File.signatureFrom above sig file os := by
  induction file generalizing above sig os with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hos
    rw [List.append_nil]
    rfl
  | cons it file ih =>
    obtain ⟨q, os, rfl⟩ : ∃ q os', os = q :: os' := by
      cases os with
      | nil => exact absurd hos (Nat.succ_ne_zero _).symm
      | cons q os => exact ⟨q, os, rfl⟩
    simp only [List.cons_append, File.signatureFrom]
    rw [ih (Nat.succ.inj hos), List.append_assoc, List.singleton_append]

/-- The signature of a file with a last item is the entry of this item, then the signature of the
items above it. -/
theorem File.signature_append {file : File} {os : List Grade} (item : Item) (p : Grade)
    (hos : os.length = file.length) :
    (file ++ [item]).signature (os ++ [p]) = item.entry file p :: file.signature os := by
  simpa [File.signature] using File.signatureFrom_append (above := []) (sig := []) item p hos

/-- The entries of the signature of items after a signature `sig` are those of `sig` and those of
the items, each below the items above it. -/
theorem File.mem_signatureFrom {above : File} {sig : Signature} {file : File} {os : List Grade}
    (hos : os.length = file.length) {e : Entry} :
    e ∈ File.signatureFrom above sig file os ↔ e ∈ sig ∨
      ∃ i, ∃ hi : i < file.length, e = file[i].entry (above ++ file.take i) (os[i]'(hos ▸ hi)) := by
  induction file generalizing above sig os with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hos
    exact ⟨.inl, fun h => h.elim id fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | cons it file ih =>
    obtain ⟨q, os, rfl⟩ : ∃ q os', os = q :: os' := by
      cases os with
      | nil => exact absurd hos (Nat.succ_ne_zero _).symm
      | cons q os => exact ⟨q, os, rfl⟩
    have hos' : os.length = file.length := Nat.succ.inj hos
    have hshift {i : Nat} (hi : i < file.length) :
        file[i].entry (above ++ [it] ++ file.take i) (os[i]'(hos' ▸ hi)) =
          ((it :: file)[i + 1]'(Nat.succ_lt_succ hi)).entry (above ++ (it :: file).take (i + 1))
            ((q :: os)[i + 1]'(hos ▸ Nat.succ_lt_succ hi)) := by
      rw [List.append_assoc, List.singleton_append]
      rfl
    have hfirst : it.entry above q = (it :: file)[0].entry (above ++ (it :: file).take 0)
        ((q :: os)[0]'(hos ▸ Nat.succ_pos _)) := by
      rw [List.take_zero, List.append_nil]
      rfl
    simp only [File.signatureFrom, ih hos', List.mem_cons]
    constructor
    · rintro ((rfl | h) | ⟨i, hi, rfl⟩)
      · exact .inr ⟨0, Nat.succ_pos _, hfirst⟩
      · exact .inl h
      · exact .inr ⟨i + 1, Nat.succ_lt_succ hi, hshift hi⟩
    · rintro (h | ⟨_ | i, hi, rfl⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl hfirst.symm)
      · exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, (hshift (Nat.lt_of_succ_lt_succ hi)).symm⟩

/-- The entries of the signature of a file are those of its items, each below the items above
it. -/
theorem File.mem_signature {file : File} {os : List Grade} (hos : os.length = file.length)
    {e : Entry} :
    e ∈ file.signature os ↔
      ∃ i, ∃ hi : i < file.length, e = file[i].entry (file.take i) (os[i]'(hos ▸ hi)) := by
  simp [File.signature, File.mem_signatureFrom hos]

/-- The entry of each item of a file is in its signature. -/
theorem File.entry_mem_signature {file : File} {os : List Grade} (hos : os.length = file.length)
    {i : Nat} (hi : i < file.length) :
    file[i].entry (file.take i) (os[i]'(hos ▸ hi)) ∈ file.signature os :=
  (File.mem_signature hos).2 ⟨i, hi, rfl⟩

/-- The signature of a file holds no constant declaration. -/
theorem File.not_mem_signature_constantDeclaration {file : File} {os : List Grade}
    (hos : os.length = file.length) (c : ConstantDeclaration) :
    .constantDeclaration c ∉ file.signature os := by
  rw [File.mem_signature hos]
  rintro ⟨i, hi, h⟩
  unfold Item.entry at h
  split at h <;> cases h

/-- The names that the entry of an item introduces are names that the item introduces. -/
theorem Item.mem_entry_names {above : File} {p : Grade} {item : Item} {n : Sic.Core.Name}
    (h : n ∈ (item.entry above p).names) : ∃ m ∈ item.names, n = m.toCore := by
  refine ⟨item.name, List.mem_cons_self, ?_⟩
  unfold Item.entry at h
  split at h <;> exact List.mem_singleton.1 h

/-- A name that no item of a file introduces is fresh in its signature. -/
theorem File.fresh {file : File} {os : List Grade} (hos : os.length = file.length) {n : Name}
    (h : n.bytes ∉ file.names) : ∀ e ∈ file.signature os, n.toCore ∉ e.names := by
  intro e he hn
  obtain ⟨i, hi, rfl⟩ := (File.mem_signature hos).1 he
  obtain ⟨m, hm, he⟩ := Item.mem_entry_names hn
  obtain rfl := Name.toCore_injective he
  exact h (List.mem_flatMap.2 ⟨_, List.getElem_mem hi, List.mem_map_of_mem hm⟩)

/-- The entry of a declaration of a file is in the signature of the file. -/
theorem File.typeDeclaration_mem_signature {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {j : Nat} (hj : j < pre.length) (hd : pre[j].IsDeclaration) :
    .typeDeclaration pre[j].typeDeclaration ∈ pre.signature os := by
  have he := File.entry_mem_signature hos hj
  rwa [Item.entry, ite_eq_left hd] at he

/-- The entry of a definition of a file is in the signature of the file. -/
theorem File.constantDefinition_mem_signature {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {j : Nat} (hj : j < pre.length) (hd : ¬pre[j].IsDeclaration) :
    .constantDefinition (pre[j].constantDefinition (pre.take j) (os[j]'(hos ▸ hj))) ∈
      pre.signature os := by
  have he := File.entry_mem_signature hos hj
  rwa [Item.entry, ite_eq_right hd] at he

/-- The declaration of a name that denotes a declared type below the items of a file is in the
signature of the file. -/
theorem File.declaration_of_denotation?_eq_type {pre : File} {os : List Grade}
    (hos : os.length = pre.length) {n : Name} (h : pre.denotation? n = some .type) :
    ∃ d : Item, .typeDeclaration d.typeDeclaration ∈ pre.signature os ∧ d.name = n := by
  obtain ⟨j, hj, h⟩ := File.exists_of_denotation?_eq_some h
  obtain ⟨hd, rfl⟩ := Item.denotation?_eq_type h
  exact ⟨_, File.typeDeclaration_mem_signature hos hj hd, rfl⟩

end SicFront
