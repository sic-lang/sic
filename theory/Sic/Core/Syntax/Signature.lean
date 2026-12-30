module

public import Sic.Core.Syntax
public import Sic.Grading.GradeSet
import Sic.Core.Syntax.Terms

/-!
# Properties of the Signatures

This module states properties of the signatures of annex 08 of RFC 36: the names of the type
declarations, the entries, the types, the constructors and the destructors of a signature whose
names are distinct are unique, and so are the parameters of the fields of a constructor, of the
arguments of a destructor and the position of a declared type.
The cases of a block are its constructors, or its destructors, each with the position of its type:
a constructor or a destructor of a type is in a case, and a case holds the position of its type.
In a signature whose names are distinct, what the erasure of a corecursor reads of its type at each
case is found there: the grades and the arguments of the destructors and the types that they resume,
and the case of each branch of a corecursor, with its destructor and its state.
`Signature.ErasesPropDestructors` names the property, which well-formed signatures have, that the
destructors of the blocks of propositions are erased.

ADE have no signatures: their definitions are in their contexts.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Memberships

A signature keeps the memberships of the signatures that it extends, a data type or a codata type is
a declared type, and a destructor at a position is recursive only on a type of its block, and only
when one of the destructors is. -/

theorem Signature.HasConstant.mono {sig sig' : Signature} (hs : sig ⊆ sig') {f : Name}
    {j k g : Nat} {m : Mode} {p : Grade} {A : Instance j g → Term k []}
    {κ : Instance j g → Universe k} :
    sig.HasConstant f j k g m p A κ → sig'.HasConstant f j k g m p A κ
  | .constantDefinition h => .constantDefinition (hs h)
  | .constantDeclaration h => .constantDeclaration (hs h)

theorem Destructors.recursionAt_eq_none {k : Nat} {names : List Name} {Γ : Scope} {ns : List Name}
    {ds : Destructors k Γ ns} (h : ∀ r ∈ ds.recursion names, r = none) (i : Nat) :
    ds.recursionAt names i = none := by
  unfold Destructors.recursionAt
  cases hi : (ds.recursion names)[i]? with
  | none => rfl
  | some r => rw [h r (List.mem_of_getElem? hi)]; rfl

theorem Destructors.recursionAt_mem {k : Nat} {names : List Name} {D : Name} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {i : Nat} →
      ds.recursionAt names i = some D → D ∈ names
  | _, _, .nil, _, h => by simp [Destructors.recursionAt, Destructors.recursion] at h
  | _, _, .cons _ _ _ _ _ B _ _ _, 0, h => Term.blockName_mem (A := B) (by
      simpa [Destructors.recursionAt, Destructors.recursion] using h)
  | _, _, .cons _ _ _ _ _ _ _ _ ds, i + 1, h => Destructors.recursionAt_mem (ds := ds) (i := i)
      (by simpa [Destructors.recursionAt, Destructors.recursion] using h)

theorem Signature.HasDataType.hasDeclaredType {sig : Signature} {D : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T) :
    sig.HasDeclaredType D decl :=
  ⟨h.1, .inl ⟨T, h.2.1, h.2.2⟩⟩

theorem Signature.HasCodataType.hasDeclaredType {sig : Signature} {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) : sig.HasDeclaredType D decl :=
  ⟨h.1, .inr ⟨T, h.2.1, h.2.2⟩⟩

/-! ## Names of the Declarations

The names of a type declaration are those of its data types and of its codata types, and the data
types of a declaration whose names are distinct have distinct names, at their positions. -/

theorem TypeDeclaration.names_eq (decl : TypeDeclaration) :
    decl.names = decl.dataTypes.map (·.name) ++ decl.codataTypes.map (·.name) := by
  simp only [TypeDeclaration.names, TypeDeclaration.dataTypes, TypeDeclaration.codataTypes]
  split <;> simp

theorem TypeDeclaration.name_mem_names {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes) :
    T.name ∈ decl.names :=
  decl.names_eq ▸ List.mem_append_left _ (List.mem_map_of_mem hT)

theorem TypeDeclaration.mem_names_of_dataTypes {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {D : Name} (hD : D ∈ decl.names) : ∃ T' ∈ decl.dataTypes, T'.name = D := by
  unfold TypeDeclaration.dataTypes at hT ⊢
  unfold TypeDeclaration.names at hD
  split at hT
  · rename_i heq
    rw [heq] at hD
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hD
    exact ⟨T', hT', rfl⟩
  · cases hT

theorem TypeDeclaration.mem_names_of_codataTypes {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {D : Name} (hD : D ∈ decl.names) : ∃ T' ∈ decl.codataTypes, T'.name = D := by
  unfold TypeDeclaration.codataTypes at hT ⊢
  unfold TypeDeclaration.names at hD
  split at hT
  · cases hT
  · rename_i heq
    rw [heq] at hD
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hD
    exact ⟨T', hT', rfl⟩

/-- A name of a declaration is that of a data type or of a codata type of it. -/
theorem TypeDeclaration.mem_names_cases {decl : TypeDeclaration} {D : Name} (hD : D ∈ decl.names) :
    (∃ T ∈ decl.dataTypes, T.name = D) ∨ ∃ T ∈ decl.codataTypes, T.name = D :=
  (List.mem_append.1 (decl.names_eq ▸ hD)).imp List.mem_map.1 List.mem_map.1

theorem TypeDeclaration.dataTypes_nodup {decl : TypeDeclaration} (h : decl.names.Nodup) :
    (decl.dataTypes.map (·.name)).Nodup :=
  (List.nodup_append.1 (decl.names_eq ▸ h)).1

theorem TypeDeclaration.idxOf_dataTypes {decl : TypeDeclaration} (h : decl.names.Nodup) {j : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.dataTypes[j]? = some T) :
    decl.names.idxOf T.name = j := by
  obtain ⟨hj', he⟩ := List.getElem?_eq_some_iff.1 hj
  have hl : j < decl.names.length := by
    rw [decl.names_eq, List.length_append, List.length_map]
    omega
  have hn : decl.names[j] = T.name := by
    have hm : j < (decl.dataTypes.map (·.name)).length := by rw [List.length_map]; exact hj'
    simp only [decl.names_eq]
    rw [List.getElem_append_left hm, List.getElem_map, he]
  rw [← hn]
  exact h.idxOf_getElem j hl

/-! ## Uniqueness of the Data Types

In a signature whose names are distinct, an entry introduces distinct names that no other entry
introduces, and a constant, a data type and its instances are unique, with constructors of distinct
names. -/

/-- In a signature whose names are distinct, a name is introduced by one entry at most.
RFC: `\mathsf{unique}_\Sigma` -/
theorem Signature.Distinct.entry_unique : {sig : Signature} → sig.Distinct → {e₁ e₂ : Entry} →
    {n : Name} → e₁ ∈ sig → e₂ ∈ sig → n ∈ e₁.names → n ∈ e₂.names → e₁ = e₂ := by
  intro sig
  induction sig with
  | nil => intro _ _ _ _ h₁; cases h₁
  | cons e sig ih =>
    intro hd e₁ e₂ n h₁ h₂ hn₁ hn₂
    obtain ⟨h, -, hfresh, -⟩ := hd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd hn₂ (hfresh _ h₂' n hn₁)
    · exact absurd hn₁ (hfresh _ h₁' n hn₂)
    · exact ih h h₁' h₂' hn₁ hn₂

theorem Signature.Distinct.nodup : {sig : Signature} → sig.Distinct → {e : Entry} → e ∈ sig →
    e.names.Nodup
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h, hn, _, _⟩, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact hn
    · exact h.nodup he

theorem Signature.Distinct.hasConstant_unique {sig : Signature} (hd : sig.Distinct) {f : Name}
    {j₁ k₁ g₁ j₂ k₂ g₂ : Nat} {m₁ m₂ : Mode} {p₁ p₂ : Grade} {A₁ : Instance j₁ g₁ → Term k₁ []}
    {A₂ : Instance j₂ g₂ → Term k₂ []} {κ₁ : Instance j₁ g₁ → Universe k₁}
    {κ₂ : Instance j₂ g₂ → Universe k₂} (h₁ : sig.HasConstant f j₁ k₁ g₁ m₁ p₁ A₁ κ₁)
    (h₂ : sig.HasConstant f j₂ k₂ g₂ m₂ p₂ A₂ κ₂) :
    j₁ = j₂ ∧ k₁ = k₂ ∧ g₁ = g₂ ∧ m₁ = m₂ ∧ p₁ = p₂ ∧ HEq A₁ A₂ := by
  cases h₁ with
  | constantDefinition hm₁ =>
    generalize hf : ConstantDefinition.name _ = f at h₂
    cases h₂ with
    | constantDefinition hm₂ =>
      cases hd.entry_unique hm₁ hm₂ (List.mem_singleton_self _) (hf ▸ List.mem_singleton_self _)
      exact ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩
    | constantDeclaration hm₂ =>
      nomatch hd.entry_unique hm₁ hm₂ (List.mem_singleton_self _) (hf ▸ List.mem_singleton_self _)
  | constantDeclaration hm₁ =>
    generalize hf : ConstantDeclaration.name _ = f at h₂
    cases h₂ with
    | constantDefinition hm₂ =>
      nomatch hd.entry_unique hm₁ hm₂ (List.mem_singleton_self _) (hf ▸ List.mem_singleton_self _)
    | constantDeclaration hm₂ =>
      cases hd.entry_unique hm₁ hm₂ (List.mem_singleton_self _) (hf ▸ List.mem_singleton_self _)
      exact ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

theorem Signature.Distinct.hasDataType_unique {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl₁ decl₂ : TypeDeclaration}
    {T₁ : DataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : DataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope}
    (h₁ : sig.HasDataType D decl₁ T₁) (h₂ : sig.HasDataType D decl₂ T₂) :
    decl₁ = decl₂ ∧ HEq T₁ T₂ := by
  obtain ⟨hm₁, hT₁, hn₁⟩ := h₁
  obtain ⟨hm₂, hT₂, hn₂⟩ := h₂
  have he := hd.entry_unique hm₁ hm₂ (n := D) (hn₁ ▸ TypeDeclaration.name_mem_names hT₁)
    (hn₂ ▸ TypeDeclaration.name_mem_names hT₂)
  injection he with he
  subst he
  exact ⟨rfl, heq_of_eq (List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hm₁)) hT₁
    hT₂ (hn₁.trans hn₂.symm))⟩

theorem Signature.Distinct.dataInst_unique {sig : Signature} (hd : sig.Distinct)
    {decl₁ decl₂ : TypeDeclaration} {D₁ D₂ : Name}
    {T₁ : DataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : DataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope}
    (h₁ : sig.HasDataType D₁ decl₁ T₁) (h₂ : sig.HasDataType D₂ decl₂ T₂) {k : Nat} {Γ : Scope}
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level k)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs k Γ decl₁.scope} {as₂ : InstanceArgs k Γ decl₂.scope}
    (he : Term.inst D₁ qs₁ ls₁ ps₁ as₁ = Term.inst D₂ qs₂ ls₂ ps₂ as₂) :
    D₁ = D₂ ∧ decl₁ = decl₂ ∧ HEq T₁ T₂ ∧ qs₁ = qs₂ ∧ ls₁ = ls₂ ∧ ps₁ = ps₂ ∧ HEq as₁ as₂ := by
  obtain ⟨-, rfl, rfl, rfl, rfl, has⟩ := Term.inst.inj he
  obtain ⟨rfl, hT⟩ := hd.hasDataType_unique h₁ h₂
  exact ⟨rfl, rfl, hT, rfl, rfl, rfl, has⟩

theorem Signature.Distinct.constructors_nodup : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : DataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasDataType D decl T → (T.constructors.map (·.name)).Nodup
  | [], _, _, _, _, h => nomatch h.1
  | _ :: _, ⟨hd, _, _, hc⟩, _, _, _, ⟨he, hT, hn⟩ => by
    rcases List.mem_cons.1 he with he | he
    · subst he; exact hc.1 _ hT
    · exact hd.constructors_nodup ⟨he, hT, hn⟩

/-! ## Names of the Codata Types

The codata types of a declaration whose names are distinct have distinct names, at their positions,
and a declaration has no data type or no codata type. -/

theorem TypeDeclaration.codata_name_mem_names {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes) :
    T.name ∈ decl.names :=
  decl.names_eq ▸ List.mem_append_right _ (List.mem_map_of_mem hT)

theorem Signature.HasDeclaredType.mem_names {sig : Signature} {D : Name} {decl : TypeDeclaration}
    (h : sig.HasDeclaredType D decl) : D ∈ decl.names := by
  rcases h.2 with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
  · exact TypeDeclaration.name_mem_names hT
  · exact TypeDeclaration.codata_name_mem_names hT

/-- A name of a type declaration of the signature names a declared type. -/
theorem Signature.HasDeclaredType.of_mem_names {sig : Signature} {decl : TypeDeclaration}
    (h : .typeDeclaration decl ∈ sig) {D : Name} (hD : D ∈ decl.names) :
    sig.HasDeclaredType D decl := by
  rw [decl.names_eq] at hD
  refine ⟨h, (List.mem_append.1 hD).imp (fun hD => ?_) fun hD => ?_⟩ <;>
    exact List.mem_map.1 hD

theorem TypeDeclaration.codataTypes_nodup {decl : TypeDeclaration} (h : decl.names.Nodup) :
    (decl.codataTypes.map (·.name)).Nodup :=
  (List.nodup_append.1 (decl.names_eq ▸ h)).2.1

theorem TypeDeclaration.dataTypes_codataTypes (decl : TypeDeclaration) :
    decl.dataTypes = [] ∨ decl.codataTypes = [] := by
  simp only [TypeDeclaration.dataTypes, TypeDeclaration.codataTypes]
  split <;> simp

theorem TypeDeclaration.idxOf?_codataTypes {decl : TypeDeclaration} (h : decl.names.Nodup)
    {j : Nat} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.codataTypes[j]? = some T) : decl.names.idxOf? T.name = some j := by
  have hD : decl.dataTypes = [] := by
    rcases decl.dataTypes_codataTypes with h' | h'
    · exact h'
    · rw [h'] at hj; cases hj
  have hn : decl.names = decl.codataTypes.map (·.name) := by
    rw [decl.names_eq, hD, List.map_nil, List.nil_append]
  refine List.idxOf?_of_getElem? h ?_
  rw [hn, List.getElem?_map, hj]
  rfl

theorem TypeDeclaration.idxOf_codataTypes {decl : TypeDeclaration} (h : decl.names.Nodup)
    {j : Nat} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.codataTypes[j]? = some T) : decl.names.idxOf T.name = j := by
  have hD : decl.dataTypes = [] := by
    rcases decl.dataTypes_codataTypes with h' | h'
    · exact h'
    · rw [h'] at hj; cases hj
  obtain ⟨hj', he⟩ := List.getElem?_eq_some_iff.1 hj
  have hn : decl.names = decl.codataTypes.map (·.name) := by
    rw [decl.names_eq, hD, List.map_nil, List.nil_append]
  have hl : j < decl.names.length := by
    rw [hn, List.length_map]
    exact hj'
  have hname : decl.names[j] = T.name := by
    simp only [hn, List.getElem_map, he]
  rw [← hname]
  exact h.idxOf_getElem j hl

/-! ## Uniqueness of the Codata Types

In a signature whose names are distinct, a codata type and its destructors have one declaration and
distinct names, and no declared type is both a data type and a codata type. -/

theorem Signature.Distinct.hasCodataType_unique {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl₁ decl₂ : TypeDeclaration}
    {T₁ : CodataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : CodataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope}
    (h₁ : sig.HasCodataType D decl₁ T₁) (h₂ : sig.HasCodataType D decl₂ T₂) :
    decl₁ = decl₂ ∧ HEq T₁ T₂ := by
  obtain ⟨hm₁, hT₁, hn₁⟩ := h₁
  obtain ⟨hm₂, hT₂, hn₂⟩ := h₂
  have he := hd.entry_unique hm₁ hm₂ (n := D) (hn₁ ▸ TypeDeclaration.codata_name_mem_names hT₁)
    (hn₂ ▸ TypeDeclaration.codata_name_mem_names hT₂)
  injection he with he
  subst he
  exact ⟨rfl, heq_of_eq (List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hm₁))
    hT₁ hT₂ (hn₁.trans hn₂.symm))⟩

theorem Signature.Distinct.codataInst_unique {sig : Signature} (hd : sig.Distinct)
    {decl₁ decl₂ : TypeDeclaration} {D₁ D₂ : Name}
    {T₁ : CodataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : CodataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope}
    (h₁ : sig.HasCodataType D₁ decl₁ T₁) (h₂ : sig.HasCodataType D₂ decl₂ T₂) {k : Nat} {Γ : Scope}
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level k)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs k Γ decl₁.scope} {as₂ : InstanceArgs k Γ decl₂.scope}
    (he : Term.inst D₁ qs₁ ls₁ ps₁ as₁ = Term.inst D₂ qs₂ ls₂ ps₂ as₂) :
    D₁ = D₂ ∧ decl₁ = decl₂ ∧ HEq T₁ T₂ ∧ qs₁ = qs₂ ∧ ls₁ = ls₂ ∧ ps₁ = ps₂ ∧ HEq as₁ as₂ := by
  obtain ⟨-, rfl, rfl, rfl, rfl, has⟩ := Term.inst.inj he
  obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h₁ h₂
  exact ⟨rfl, rfl, hT, rfl, rfl, rfl, has⟩

theorem Signature.Distinct.not_hasDataType_hasCodataType {sig : Signature} (hd : sig.Distinct)
    {D : Name} {decl₁ decl₂ : TypeDeclaration}
    {T₁ : DataType decl₁.sorts decl₁.grades decl₁.levels decl₁.scope}
    {T₂ : CodataType decl₂.sorts decl₂.grades decl₂.levels decl₂.scope}
    (h₁ : sig.HasDataType D decl₁ T₁) (h₂ : sig.HasCodataType D decl₂ T₂) : False := by
  obtain ⟨hm₁, hT₁, hn₁⟩ := h₁
  obtain ⟨hm₂, hT₂, hn₂⟩ := h₂
  have he := hd.entry_unique hm₁ hm₂ (n := D) (hn₁ ▸ TypeDeclaration.name_mem_names hT₁)
    (hn₂ ▸ TypeDeclaration.codata_name_mem_names hT₂)
  injection he with he
  subst he
  rcases decl₁.dataTypes_codataTypes with h | h
  · rw [h] at hT₁; exact nomatch hT₁
  · rw [h] at hT₂; exact nomatch hT₂

theorem Signature.Distinct.destructors_nodup : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : CodataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasCodataType D decl T → T.destructors.Nodup
  | [], _, _, _, _, h => nomatch h.1
  | _ :: _, ⟨hd, _, _, hc⟩, _, _, _, ⟨he, hT, hn⟩ => by
    rcases List.mem_cons.1 he with he | he
    · subst he; exact hc.2 _ hT
    · exact hd.destructors_nodup ⟨he, hT, hn⟩

/-! ## Cases

The cases of a block are its constructors or its destructors, each with the position of its type,
and in a signature whose names are distinct the case of a constructor or of a destructor is its case
in the block of its declaration. -/

theorem TypeDeclaration.mem_casesFrom {α β : Type} {f : α → List β} :
    {i : Nat} → {Ts : List α} → {x : Nat × α × β} →
      x ∈ TypeDeclaration.casesFrom f i Ts → x.2.1 ∈ Ts ∧ x.2.2 ∈ f x.2.1
  | _, [], _, h => nomatch h
  | _, _ :: _, _, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self, hc⟩
    · obtain ⟨h₁, h₂⟩ := TypeDeclaration.mem_casesFrom h
      exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

theorem TypeDeclaration.getElem?_of_mem_casesFrom {α β : Type} {f : α → List β} :
    {i : Nat} → {Ts : List α} → {j' : Nat} → {T : α} → {c : β} →
      (j', T, c) ∈ TypeDeclaration.casesFrom f i Ts → i ≤ j' ∧ Ts[j' - i]? = some T
  | _, [], _, _, _, h => nomatch h
  | i, _ :: Ts, j', _, _, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨_, _, he⟩ := List.mem_map.1 h
      cases he
      exact ⟨Nat.le_refl _, by simp⟩
    · obtain ⟨hle, hT⟩ := TypeDeclaration.getElem?_of_mem_casesFrom h
      refine ⟨Nat.le_of_succ_le hle, ?_⟩
      have he : j' - i = (j' - (i + 1)) + 1 := by omega
      rw [he, List.getElem?_cons_succ]
      exact hT

theorem TypeDeclaration.mem_casesFrom_of {α β : Type} {f : α → List β} :
    {i : Nat} → {Ts : List α} → {j' : Nat} → {T : α} → {c : β} → Ts[j']? = some T → c ∈ f T →
      (i + j', T, c) ∈ TypeDeclaration.casesFrom f i Ts
  | _, [], _, _, _, h, _ => nomatch h
  | i, _ :: Ts, 0, _, _, h, hc => by
    cases h
    exact List.mem_append_left _ (List.mem_map_of_mem hc)
  | i, _ :: Ts, j' + 1, _, _, h, hc => by
    have he : i + (j' + 1) = (i + 1) + j' := by omega
    rw [he]
    exact List.mem_append_right _ (TypeDeclaration.mem_casesFrom_of h hc)

theorem TypeDeclaration.dataTypes_getElem?_of_cases {decl : TypeDeclaration} {j : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : (j, T, con) ∈ decl.cases) : decl.dataTypes[j]? = some T :=
  (TypeDeclaration.getElem?_of_mem_casesFrom h).2

theorem TypeDeclaration.codataTypes_getElem?_of_codataCases {decl : TypeDeclaration} {j : Nat}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
    (h : (j, T, d) ∈ decl.codataCases) : decl.codataTypes[j]? = some T :=
  (TypeDeclaration.getElem?_of_mem_casesFrom h).2

theorem TypeDeclaration.mem_cases_of {decl : TypeDeclaration} {j : Nat}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hj : decl.dataTypes[j]? = some T) (hc : con ∈ T.constructors) : (j, T, con) ∈ decl.cases :=
  Nat.zero_add j ▸ TypeDeclaration.mem_casesFrom_of hj hc

theorem TypeDeclaration.mem_codataCases_of {decl : TypeDeclaration} {j : Nat}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
    (hj : decl.codataTypes[j]? = some T) (hd : d ∈ T.destructors) :
    (j, T, d) ∈ decl.codataCases :=
  Nat.zero_add j ▸ TypeDeclaration.mem_casesFrom_of hj hd

theorem TypeDeclaration.exists_cases {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hcon : con ∈ T.constructors) :
    ∃ i j : Nat, decl.cases[i]? = some (j, T, con) ∧ decl.dataTypes[j]? = some T := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
  have hmem := TypeDeclaration.mem_cases_of hj hcon
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  exact ⟨i, j, hi, hj⟩

theorem Signature.constructorCase_of_mem {sig : Signature} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hdecl : .typeDeclaration decl ∈ sig) (hT : T ∈ decl.dataTypes) (hc : con ∈ T.constructors) :
    ∃ i, sig.constructorCase T.name con.name = some i := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
  have hm := TypeDeclaration.mem_cases_of hj hc
  have he : (Entry.constructorCase T.name con.name (.typeDeclaration decl)).isSome := by
    simp only [Entry.constructorCase,
      Entry.lookup_typeDeclaration (TypeDeclaration.name_mem_names hT), List.findIdx?_isSome,
      List.any_eq_true]
    exact ⟨_, hm, show (T.name == T.name && con.name == con.name) = true by
      rw [show (T.name == T.name) = true from decide_eq_true rfl,
        show (con.name == con.name) = true from decide_eq_true rfl]; rfl⟩
  clear hm hj
  induction sig with
  | nil => nomatch hdecl
  | cons e sig ih =>
    show ∃ i, (e :: sig).findSome? (Entry.constructorCase T.name con.name) = some i
    cases he' : Entry.constructorCase T.name con.name e with
    | some i => exact ⟨i, by rw [List.findSome?_cons, he']⟩
    | none =>
      rw [List.findSome?_cons, he']
      rcases List.mem_cons.1 hdecl with h | h
      · subst h
        rw [he'] at he
        nomatch he
      · exact ih h

theorem Signature.destructorCase_of_mem {sig : Signature} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
    (hdecl : .typeDeclaration decl ∈ sig) (hT : T ∈ decl.codataTypes) (hdm : d ∈ T.destructors) :
    ∃ i, sig.destructorCase T.name d = some i := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT
  have hc := TypeDeclaration.mem_codataCases_of hj hdm
  have he : (Entry.destructorCase T.name d (.typeDeclaration decl)).isSome := by
    simp only [Entry.destructorCase,
      Entry.lookup_typeDeclaration (TypeDeclaration.codata_name_mem_names hT), List.findIdx?_isSome,
      List.any_eq_true]
    exact ⟨_, hc, show (T.name == T.name && d == d) = true by
      rw [show (T.name == T.name) = true from decide_eq_true rfl,
        show (d == d) = true from decide_eq_true rfl]; rfl⟩
  clear hc hj
  induction sig with
  | nil => nomatch hdecl
  | cons e sig ih =>
    show ∃ i, (e :: sig).findSome? (Entry.destructorCase T.name d) = some i
    cases he' : Entry.destructorCase T.name d e with
    | some i => exact ⟨i, by rw [List.findSome?_cons, he']⟩
    | none =>
      rw [List.findSome?_cons, he']
      rcases List.mem_cons.1 hdecl with h | h
      · subst h
        rw [he'] at he
        nomatch he
      · exact ih h

theorem TypeDeclaration.casesFrom_nodup {α β : Type} {f : α → List β} {nα : α → Name}
    {nβ : β → Name} :
    {i : Nat} → {Ts : List α} → (Ts.map nα).Nodup → (∀ T ∈ Ts, ((f T).map nβ).Nodup) →
        ((TypeDeclaration.casesFrom f i Ts).map fun x => (nα x.2.1, nβ x.2.2)).Nodup
  | _, [], _, _ => List.nodup_nil
  | i, T :: Ts, hn, hc => by
    rw [List.map_cons, List.nodup_cons] at hn
    have he : (TypeDeclaration.casesFrom f i (T :: Ts)).map (fun x => (nα x.2.1, nβ x.2.2)) =
        ((f T).map nβ).map (Prod.mk (nα T)) ++
          (TypeDeclaration.casesFrom f (i + 1) Ts).map (fun x => (nα x.2.1, nβ x.2.2)) := by
      simp only [TypeDeclaration.casesFrom, List.map_append, List.map_map]
      rfl
    rw [he]
    refine List.nodup_append.2 ⟨(hc T List.mem_cons_self).map (Prod.mk (nα T))
      (fun _ _ hab he => hab (Prod.mk.inj he).2),
      TypeDeclaration.casesFrom_nodup hn.2 fun T hT => hc T (List.mem_cons_of_mem _ hT), ?_⟩
    intro a ha b hb hab
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have hn' : nα T = nα x.2.1 := congrArg Prod.fst hab
    exact hn.1 (hn' ▸ List.mem_map_of_mem (TypeDeclaration.mem_casesFrom hx).1)

theorem Signature.Distinct.cases_nodup {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (h : .typeDeclaration decl ∈ sig) :
    (decl.cases.map fun x => (x.2.1.name, x.2.2.name)).Nodup :=
  TypeDeclaration.casesFrom_nodup (TypeDeclaration.dataTypes_nodup (hd.nodup h)) fun _ hT =>
    hd.constructors_nodup ⟨h, hT, rfl⟩

theorem Signature.Distinct.codataCases_nodup {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (h : .typeDeclaration decl ∈ sig) :
    (decl.codataCases.map fun x => (x.2.1.name, x.2.2)).Nodup :=
  TypeDeclaration.casesFrom_nodup (nβ := id) (TypeDeclaration.codataTypes_nodup (hd.nodup h))
    fun _ hT => by rw [List.map_id]; exact hd.destructors_nodup ⟨h, hT, rfl⟩

theorem Entry.constructorCase_of_not_mem {D c : Name} :
    {e : Entry} → D ∉ e.names → Entry.constructorCase D c e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.constructorCase_of_not_mem {D c : Name} :
    {sig : Signature} → (∀ e ∈ sig, D ∉ e.names) → sig.constructorCase D c = none :=
  fun h => Signature.findSome?_lookup_of_not_mem h

theorem Signature.Distinct.constructorCase {c : Name} : {sig : Signature} → sig.Distinct →
    {D : Name} → {decl : TypeDeclaration} →
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} → sig.HasDataType D decl T →
    sig.constructorCase D c = Entry.constructorCase D c (.typeDeclaration decl) := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩
  have hDm : _ ∈ _ := hD ▸ TypeDeclaration.name_mem_names hT
  unfold Signature.constructorCase Entry.constructorCase
  rw [Entry.lookup_typeDeclaration hDm]
  exact hd.findSome?_lookup hm hDm

/-- A constructor of a data type of a signature whose names are distinct has a case. -/
theorem Signature.Distinct.constructorCase_of_mem {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : con ∈ T.constructors) :
    ∃ i, sig.constructorCase D con.name = some i := by
  obtain ⟨hm, hT, rfl⟩ := h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hT
  rw [hd.constructorCase ⟨hm, hT, rfl⟩]
  simp only [Entry.constructorCase,
    Entry.lookup_typeDeclaration (TypeDeclaration.name_mem_names hT)]
  exact Option.isSome_iff_exists.1 (List.findIdx?_isSome_of_mem
    (p := fun x => x.2.1.name == T.name && x.2.2.name == con.name)
    (TypeDeclaration.mem_casesFrom_of (i := 0) hj hc)
    (by simp only [Bool.and_eq_true, beq_iff_eq, and_self]))

theorem Entry.destructorCase_of_not_mem {D d : Name} :
    {e : Entry} → D ∉ e.names → Entry.destructorCase D d e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.destructorCase_of_not_mem {D d : Name} :
    {sig : Signature} → (∀ e ∈ sig, D ∉ e.names) → sig.destructorCase D d = none :=
  fun h => Signature.findSome?_lookup_of_not_mem h

theorem Signature.Distinct.destructorCase {d : Name} : {sig : Signature} → sig.Distinct →
    {D : Name} → {decl : TypeDeclaration} →
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} → sig.HasCodataType D decl T →
    sig.destructorCase D d = Entry.destructorCase D d (.typeDeclaration decl) := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩
  have hDm : _ ∈ _ := hD ▸ TypeDeclaration.codata_name_mem_names hT
  unfold Signature.destructorCase Entry.destructorCase
  rw [Entry.lookup_typeDeclaration hDm]
  exact hd.findSome?_lookup hm hDm

theorem Signature.Distinct.destructorCase_of_codataCases {sig : Signature} (hd : sig.Distinct)
    {decl : TypeDeclaration} (hdecl : .typeDeclaration decl ∈ sig) {i j : Nat}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
    (hi : decl.codataCases[i]? = some (j, T, d)) : sig.destructorCase T.name d = some i := by
  have hT := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hi)).1
  rw [hd.destructorCase ⟨hdecl, hT, rfl⟩]
  simp only [Entry.destructorCase,
    Entry.lookup_typeDeclaration (TypeDeclaration.codata_name_mem_names hT)]
  show decl.codataCases.findIdx? (fun x => x.2.1.name == T.name && x.2.2 == d) = some i
  have hs := List.findIdx?_isSome_of_mem (p := fun x => x.2.1.name == T.name && x.2.2 == d)
    (List.mem_of_getElem? hi) (by simp only [Bool.and_eq_true, beq_iff_eq, and_self])
  cases h : decl.codataCases.findIdx? (fun x => x.2.1.name == T.name && x.2.2 == d) with
  | none => rw [h] at hs; cases hs
  | some i' =>
    obtain ⟨x, hx, hpx⟩ := List.getElem?_of_findIdx?_eq_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpx
    exact congrArg some (List.getElem?_inj_of_nodup_map (hd.codataCases_nodup hdecl) hx hi
      (by rw [hpx.1, hpx.2]))

/-! ## Parameters of the Fields

An entry gives the parameters of the fields of the constructors of the types that it declares, and
only of those, and a signature whose names are distinct gives those of the declaration of a
constructor at the instance. -/

theorem Entry.fieldParams_of_mem {decl : TypeDeclaration}
    (hn : (decl.dataTypes.map (·.name)).Nodup)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    (hc : (T.constructors.map (·.name)).Nodup)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope} (hcon : con ∈ T.constructors)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Entry.fieldParams T.name con.name qs ps (.typeDeclaration decl) =
      some (con.params hqp.inst) := by
  simp only [Entry.fieldParams, Entry.lookup_typeDeclaration (TypeDeclaration.name_mem_names hT)]
  split
  · try split
    all_goals first
      | contradiction
      | rw [List.find?_of_nodup_map hn hT, Option.bind_some, List.find?_of_nodup_map hc hcon,
          Option.map_some]
  · contradiction

theorem Entry.fieldParams_of_not_mem {D c : Name} {qs : List Quality} {ps : List Grade} :
    {e : Entry} → D ∉ e.names → Entry.fieldParams D c qs ps e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.fieldParams : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : DataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasDataType D decl T → {con : Constructor decl.sorts decl.grades decl.levels decl.scope} →
    con ∈ T.constructors → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) →
    sig.fieldParams D con.name qs ps = some (con.params hqp.inst) := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ hcon _ _ hqp
  subst hD
  have hDm := TypeDeclaration.name_mem_names hT
  exact (hd.findSome?_lookup hm hDm).trans ((Entry.lookup_typeDeclaration hDm).symm.trans
    (Entry.fieldParams_of_mem (TypeDeclaration.dataTypes_nodup (hd.nodup hm)) hT
      (hd.constructors_nodup ⟨hm, hT, rfl⟩) hcon hqp))

/-! ## Requirement of the Recursion

The requirement of the recursion is below the coefficient of each recursive field that the recursor
uses. -/

theorem Parameter.recursionAxis_le {ϱ π : Multiplicity} (hπ : π ≠ .zero) :
    {xs : List (Multiplicity × Multiplicity)} → (ϱ, π) ∈ xs → Parameter.recursionAxis xs ≤ ϱ * π
  | (ϱ', π') :: xs, h => by
    simp only [Parameter.recursionAxis]
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp only [hπ, ↓reduceIte]
      exact (by decide : ∀ x z : Multiplicity, x ⊓ z ≤ x) _ _
    · have ih := Parameter.recursionAxis_le hπ h
      split
      · exact ih
      · exact (by decide : ∀ y z x : Multiplicity, z ≤ x → y ⊓ z ≤ x) _ _ _ ih

theorem Parameter.recursion_run_le {c : Grade} {es : List (List Nat)} {fs : List (List Parameter)}
    {nested : (Grade → Multiplicity) → List (Multiplicity × Multiplicity)}
    {i l : Nat} {e : List Nat} {f : List Parameter} {p : Parameter} (he : es[i]? = some e)
    (hf : fs[i]? = some f) (hl : l ∈ e) (hp : f[l]? = some p) (hc : (c * p.usage).run ≠ .zero) :
    (Parameter.recursion c es fs nested).run ≤ p.requirement.run * (c * p.usage).run := by
  refine Parameter.recursionAxis_le hc (List.mem_append_left _
    (List.mem_map.2 ⟨(p.requirement, c * p.usage), ?_, rfl⟩))
  have hx : (fun l => ((f[l]?).map fun p => (p.requirement, c * p.usage)).getD
      (Grade.unrestrictedUnrestricted, Grade.linearLinear)) l = (p.requirement, c * p.usage) := by
    simp only [hp, Option.map_some, Option.getD_some]
  rw [← hx]
  refine List.mem_flatten.2 ⟨e.map fun l => ((f[l]?).map fun p => (p.requirement, c * p.usage)).getD
    (Grade.unrestrictedUnrestricted, Grade.linearLinear),
    List.mem_of_getElem? (i := i) ?_, List.mem_map_of_mem hl⟩
  rw [List.getElem?_zipWith, he, hf]

/-! ## Parameters of the Cases

An entry gives the parameters of the cases of the blocks that it declares only, and a signature
whose names are distinct gives the parameters of the fields of the constructors of the cases of a
block, and the arguments of the destructors of its cases, from its declaration at the instance. -/

theorem Entry.caseFieldParams_of_not_mem {D : Name} {qs : List Quality} {ps : List Grade} :
    {e : Entry} → D ∉ e.names → Entry.caseFieldParams D qs ps e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.caseFieldParams : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : DataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasDataType D decl T → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) →
    sig.caseFieldParams D qs ps = some (decl.cases.map fun x =>
      x.2.2.params hqp.inst) := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ _ hqp
  subst hD
  have hDm := TypeDeclaration.name_mem_names hT
  refine (hd.findSome?_lookup hm hDm).trans ?_
  simp only [hqp, ↓reduceDIte,
    List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hm)) hT, Option.map_some]

theorem Entry.destructorArguments_of_not_mem {D : Name} {qs : List Quality} {ps : List Grade} :
    {e : Entry} → D ∉ e.names → Entry.destructorArguments D qs ps e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.destructorArguments : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : CodataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasCodataType D decl T → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) →
    sig.destructorArguments D qs ps = some (decl.codataCases.map fun x =>
      (x.1, ((x.2.1.body hqp.inst).arguments x.2.2).getD
        ⟨[], ⟨none, fun _ => none⟩, .unrestrictedUnrestricted⟩)) := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ _ hqp
  subst hD
  have hDm := TypeDeclaration.codata_name_mem_names hT
  refine (hd.findSome?_lookup hm hDm).trans ?_
  simp only [hqp, ↓reduceDIte,
    List.find?_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hm)) hT, Option.map_some]

/-! ## Destructors

Destructors with distinct names give the destructor at a position its name, its parameters, its
grade and its result, and a signature whose names are distinct gives the parameters of the arguments
of a destructor at the instance. -/

theorem Destructors.Pos.mem {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → Destructors.Pos d p q ς ds Ξ Θ B ψ → d ∈ ns
  | _, _, _, _, _, _, _, .here => List.mem_cons_self
  | _, _, _, _, _, _, _, .there h => List.mem_cons_of_mem _ h.mem

/-- A destructor of a codata type of a signature whose names are distinct has a case. -/
theorem Signature.Distinct.destructorCase_of_pos {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {I : Instance decl.sorts decl.grades} {d : Name}
    {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps}
    {B : Term decl.levels (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ) : ∃ i, sig.destructorCase D d = some i := by
  obtain ⟨hm, hT, rfl⟩ := h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hT
  obtain ⟨i, hi⟩ := List.getElem?_of_mem
    (TypeDeclaration.mem_casesFrom_of (f := CodataType.destructors) (i := 0) hj hpos.mem)
  exact ⟨i, hd.destructorCase_of_codataCases hm hi⟩

theorem Destructors.Pos.getElem?_index {k : Nat} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
        ns[hpos.index]? = some d
  | _, _, _, _, _, _, _, .here => rfl
  | _, _, _, _, _, _, _, .there h => h.getElem?_index

theorem Destructors.Pos.arguments {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        ds.arguments d = some ⟨ps, ψ, ς⟩
  | _, _, _, _, _, _, _, _, .here => by simp [Destructors.arguments]
  | _, d' :: _, _, _, _, _, _, hn, .there h => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.arguments, hne, ↓reduceIte]
    exact h.arguments (List.nodup_cons.1 hn).2

theorem Entry.argumentParams_of_mem {decl : TypeDeclaration}
    (hn : (decl.codataTypes.map (·.name)).Nodup)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    (hc : T.destructors.Nodup) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) :
    Entry.argumentParams T.name d qs ps (.typeDeclaration decl) = some ⟨ps', ψ, ς⟩ := by
  simp only [Entry.argumentParams,
    Entry.lookup_typeDeclaration (TypeDeclaration.codata_name_mem_names hT)]
  split
  · try split
    all_goals first
      | contradiction
      | rw [List.find?_of_nodup_map hn hT, Option.bind_some, hd.arguments hc]
  · contradiction

theorem Entry.argumentParams_of_not_mem {D d : Name} {qs : List Quality} {ps : List Grade} :
    {e : Entry} → D ∉ e.names → Entry.argumentParams D d qs ps e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.argumentParams : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : CodataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasCodataType D decl T → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) → {d : Name} → {p q ς : Grade} →
    {ps' : List Parameter} → {Ξ : Scope} → {Θ : Telescope decl.levels Ξ ps'} →
    {B : Term decl.levels (Ξ.extend ps'.length)} → {ψ : ResultOwnership Grade ps'.length} →
    (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
    sig.argumentParams D d qs ps = some ⟨ps', ψ, ς⟩ := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ _ hqp _ _ _ _ _ _ _ _ _ hpos
  subst hD
  have hDm := TypeDeclaration.codata_name_mem_names hT
  exact (hd.findSome?_lookup hm hDm).trans ((Entry.lookup_typeDeclaration hDm).symm.trans
    (Entry.argumentParams_of_mem (TypeDeclaration.codataTypes_nodup (hd.nodup hm)) hT
      (hd.destructors_nodup ⟨hm, hT, rfl⟩) hqp hpos))

theorem Destructors.Pos.grade {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        ds.grade d = some p
  | _, _, _, _, _, _, _, _, .here => by simp [Destructors.grade]
  | _, d' :: _, _, _, _, _, _, hn, .there h => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.grade, hne, ↓reduceIte]
    exact h.grade (List.nodup_cons.1 hn).2

theorem Destructors.Pos.params_unique {k : Nat} {d : Name} {p₁ q₁ ς₁ p₂ q₂ ς₂ : Grade}
    {ps₁ ps₂ : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ₁ Ξ₂ : Scope} →
      {Θ₁ : Telescope k Ξ₁ ps₁} → {B₁ : Term k (Ξ₁.extend ps₁.length)} →
      {ψ₁ : ResultOwnership Grade ps₁.length} → {Θ₂ : Telescope k Ξ₂ ps₂} →
      {B₂ : Term k (Ξ₂.extend ps₂.length)} → {ψ₂ : ResultOwnership Grade ps₂.length} → ns.Nodup →
      Destructors.Pos d p₁ q₁ ς₁ ds Ξ₁ Θ₁ B₁ ψ₁ → Destructors.Pos d p₂ q₂ ς₂ ds Ξ₂ Θ₂ B₂ ψ₂ →
        p₁ = p₂ ∧ ps₁ = ps₂
  | _, _, _, _, _, _, _, _, _, _, _, hn, .here, h₂ => by
    cases h₂ with
    | here => exact ⟨rfl, rfl⟩
    | there h => exact absurd h.mem (List.nodup_cons.1 hn).1
  | _, _, _, _, _, _, _, _, _, _, _, hn, .there h₁, h₂ => by
    cases h₂ with
    | here => exact absurd h₁.mem (List.nodup_cons.1 hn).1
    | there h₂ => exact h₁.params_unique (List.nodup_cons.1 hn).2 h₂

theorem Destructors.Pos.forall_of {k : Nat} {d : Name} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ns.Nodup →
      {motive : ∀ {p q ς : Grade} {ps : List Parameter} {Ξ : Scope} {Θ : Telescope k Ξ ps}
        {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length},
        Destructors.Pos d p q ς ds Ξ Θ B ψ → Prop} →
      ∀ {p₁ q₁ ς₁ : Grade} {ps₁ : List Parameter} {Ξ₁ : Scope} {Θ₁ : Telescope k Ξ₁ ps₁}
        {B₁ : Term k (Ξ₁.extend ps₁.length)} {ψ₁ : ResultOwnership Grade ps₁.length}
        (h₁ : Destructors.Pos d p₁ q₁ ς₁ ds Ξ₁ Θ₁ B₁ ψ₁), motive h₁ →
      ∀ {p₂ q₂ ς₂ : Grade} {ps₂ : List Parameter} {Ξ₂ : Scope} {Θ₂ : Telescope k Ξ₂ ps₂}
        {B₂ : Term k (Ξ₂.extend ps₂.length)} {ψ₂ : ResultOwnership Grade ps₂.length}
        (h₂ : Destructors.Pos d p₂ q₂ ς₂ ds Ξ₂ Θ₂ B₂ ψ₂), motive h₂
  | _, _, _, hn, _, _, _, _, _, _, _, _, _, .here, hm, _, _, _, _, _, _, _, _, h₂ => by
    cases h₂ with
    | here => exact hm
    | there h => exact absurd h.mem (List.nodup_cons.1 hn).1
  | _, _, _, hn, motive, _, _, _, _, _, _, _, _, .there h₁, hm, _, _, _, _, _, _, _, _, h₂ => by
    cases h₂ with
    | here => exact absurd h₁.mem (List.nodup_cons.1 hn).1
    | there h₂ =>
      exact Destructors.Pos.forall_of (List.nodup_cons.1 hn).2
        (motive := fun h => motive (.there h)) h₁ hm h₂

theorem Destructors.Pos.resultConstant {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup → Destructors.Pos d p q ς ds Ξ Θ B ψ →
        ds.resultConstant d = ψ.constant
  | _, _, _, _, _, _, _, _, .here => by simp [Destructors.resultConstant]
  | _, d' :: _, _, _, _, _, _, hn, .there h => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.resultConstant, hne, ↓reduceIte]
    exact h.resultConstant (List.nodup_cons.1 hn).2

theorem Destructors.Pos.resultSort {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → ns.Nodup →
        (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) → ds.resultSort d = some hpos.sort
  | _, _, _, _, _, _, _, _, .here => by simp [Destructors.resultSort, Destructors.Pos.sort]
  | _, d' :: _, _, _, _, _, _, hn, .there h => by
    have hne : d' ≠ d := fun he => (List.nodup_cons.1 hn).1 (he ▸ h.mem)
    simp only [Destructors.resultSort, hne, ↓reduceIte, Destructors.Pos.sort]
    exact h.resultSort (List.nodup_cons.1 hn).2

theorem Destructors.Pos.recursionAt_index {k : Nat} {d : Name} {p q ς : Grade} {ps : List Parameter}
    (names : List Name) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
        ds.recursionAt names hpos.index = B.blockName names
  | _, _, _, _, _, _, _, .here => by
    simp [Destructors.Pos.index, Destructors.recursionAt, Destructors.recursion]
  | _, _, _, _, _, _, _, .there h => by
    simp only [Destructors.Pos.index, Destructors.recursionAt, Destructors.recursion,
      List.getElem?_cons_succ]
    exact h.recursionAt_index names

theorem Destructors.exists_pos {k : Nat} {d : Name} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) → d ∈ ns →
      ∃ (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k Ξ ps)
        (B : Term k (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length),
        Nonempty (Destructors.Pos d p q ς ds Ξ Θ B ψ)
  | _, _, .nil, h => nomatch h
  | _, d' :: _, .cons p q ς Θ _ B _ ψ ds, h => by
    by_cases he : d' = d
    · subst he
      exact ⟨p, q, ς, _, _, Θ, B, ψ, ⟨.here⟩⟩
    · have h' : d ∈ _ := (List.mem_cons.1 h).resolve_left fun h'' => he h''.symm
      obtain ⟨p', q', ς', ps', Ξ, Θ', B', ψ', ⟨hpos⟩⟩ := Destructors.exists_pos ds h'
      exact ⟨p', q', ς', ps', Ξ, Θ', B', ψ', ⟨.there hpos⟩⟩

/-- Each position among the cases of a block of codata types holds a case at every instance. -/
theorem TypeDeclaration.exists_codataCase {decl : TypeDeclaration}
    (I : Instance decl.sorts decl.grades) {i : Nat} (hi : i < decl.codataCases.length) :
    ∃ c : decl.CodataCase I, c.i = i := by
  rcases hc : decl.codataCases[i]? with _ | ⟨j, T, d⟩
  · rw [List.getElem?_eq_getElem hi] at hc
    cases hc
  · obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, ⟨hd⟩⟩ := Destructors.exists_pos (T.body I)
      (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hc)).2
    exact ⟨⟨i, j, T, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hd⟩, rfl⟩

/-- Two cases at the same position are equal when the destructors of their type have distinct
names. -/
theorem TypeDeclaration.CodataCase.ext_index {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {c c' : decl.CodataCase I}
    (hn : c.T'.destructors.Nodup) (h : c'.i = c.i) : c' = c := by
  obtain ⟨i, j, T, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hd⟩ := c
  obtain ⟨i', j', T', d', p', q', ς', ps₁', Ξ', Θ', B', ψ', hi', hd'⟩ := c'
  cases h
  cases hi.symm.trans hi'
  exact Destructors.Pos.forall_of hn (motive := fun {p' q' ς' ps₁' Ξ' Θ' B' ψ'} hd' =>
    (⟨i, j, T, d, p', q', ς', ps₁', Ξ', Θ', B', ψ', hi', hd'⟩ : decl.CodataCase I) =
      ⟨i, j, T, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hd⟩) hd rfl hd'

theorem Destructors.isSome_grade {k : Nat} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) → ns.Nodup → ∀ d ∈ ns,
      ∃ p, ds.grade d = some p := fun ds hn d hd => by
  obtain ⟨p, q, ς, ps, Ξ, Θ, B, ψ, ⟨hpos⟩⟩ := Destructors.exists_pos ds hd
  exact ⟨p, hpos.grade hn⟩

/-! ## Corecursors

What the erasure of a corecursor reads of the block of a codata type comes from the entry that
declares it, and in a signature whose names are distinct from its declaration: the grades of the
destructors, the types that they resume, the case of each branch and the position of the type. -/

theorem Entry.destructorGrades_of_mem {decl : TypeDeclaration}
    (hn : (decl.codataTypes.map (·.name)).Nodup)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    (hc : ∀ T ∈ decl.codataTypes, T.destructors.Nodup) {qs : List Quality} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    ∃ gs, Entry.destructorGrades T.name qs ps (.typeDeclaration decl) = some gs ∧
      ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope) (d : Name),
        decl.codataCases[i]? = some (j, T', d) → ∀ p, (T'.body hqp.inst).grade d = some p →
          gs[i]? = some p := by
  have hall : ∀ c ∈ decl.codataCases, ∃ p, (c.2.1.body hqp.inst).grade c.2.2 = some p :=
    fun c hcm => by
      obtain ⟨hT', hd⟩ := TypeDeclaration.mem_casesFrom hcm
      exact Destructors.isSome_grade _ (hc _ hT') _ hd
  obtain ⟨gs, hgs⟩ := List.exists_mapM_eq_some hall
  refine ⟨gs, ?_, fun i j T' d hi p hpg => ?_⟩
  · simp only [Entry.destructorGrades,
      Entry.lookup_typeDeclaration (TypeDeclaration.codata_name_mem_names hT)]
    split
    · try split
      all_goals first
        | contradiction
        | rw [List.find?_of_nodup_map hn hT, Option.bind_some, hgs]
    · contradiction
  · obtain ⟨b, hb, hgi⟩ := List.getElem?_of_mapM hgs hi
    rw [hpg] at hb
    cases hb
    exact hgi

theorem Entry.destructorGrades_of_not_mem {D : Name} {qs : List Quality} {ps : List Grade} :
    {e : Entry} → D ∉ e.names → Entry.destructorGrades D qs ps e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.destructorGrades : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : CodataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasCodataType D decl T → {qs : List Quality} → {ps : List Grade} →
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) →
    ∃ gs, sig.destructorGrades D qs ps = some gs ∧
      ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope) (d : Name),
        decl.codataCases[i]? = some (j, T', d) → ∀ p, (T'.body hqp.inst).grade d = some p →
          gs[i]? = some p := by
  intro _ hd _ _ _ ⟨hm, hT, hD⟩ _ _ hqp
  subst hD
  have hDm := TypeDeclaration.codata_name_mem_names hT
  obtain ⟨gs, hg, hgs⟩ := Entry.destructorGrades_of_mem
    (TypeDeclaration.codataTypes_nodup (hd.nodup hm)) hT
    (fun T' hT' => hd.destructors_nodup ⟨hm, hT', rfl⟩) hqp
  exact ⟨gs, (hd.findSome?_lookup hm hDm).trans
    ((Entry.lookup_typeDeclaration hDm).symm.trans hg), hgs⟩

theorem Signature.Distinct.corecCase {sig : Signature} (hd : sig.Distinct) {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {k : Nat} {Γ : Scope} {n : Nat}
    {Ss : States k Γ}
    {vs : DestructorBranches k Γ}
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' → ∃ ps'' S', Ss.get j = some ⟨n, ps'', S'⟩)
    (hgl : vs.length = decl.codataCases.length)
    (hgs : ∀ (c : decl.CodataCase hqp.inst) (ps'' : List Parameter)
      (S' : Telescope k (Γ.extend n) ps''), Ss.get c.j = some ⟨n, ps'', S'⟩ →
      ∃ g, vs.get c.i = some ⟨n, ps''.length, c.ps₁.length, g⟩)
    {i : Nat} (hi : i < vs.length) :
    ∃ (c : decl.CodataCase hqp.inst) (ps'' : List Parameter) (S' : Telescope k (Γ.extend n) ps'')
      (g : Term k (((Γ.extend n).extend ps''.length).extend c.ps₁.length)),
      c.i = i ∧ Ss.get c.j = some ⟨n, ps'', S'⟩ ∧
      vs.get c.i = some ⟨n, ps''.length, c.ps₁.length, g⟩ ∧
      ((sig.destructorGrades D qs ps).getD [])[c.i]? = some c.p ∧
      ((sig.destructorArguments D qs ps).getD [])[c.i]? = some (c.j, ⟨c.ps₁, c.ψ, c.ς⟩) := by
  obtain ⟨grs, hgrs, hgri⟩ := hd.destructorGrades h hqp
  obtain ⟨⟨j, T', d⟩, hc⟩ : ∃ c, decl.codataCases[i]? = some c :=
    ⟨_, List.getElem?_eq_getElem (hgl ▸ hi)⟩
  have hcm := List.mem_of_getElem? hc
  obtain ⟨hT', hdm⟩ := TypeDeclaration.mem_casesFrom hcm
  obtain ⟨ps'', S', hSj⟩ := hSs j T' (TypeDeclaration.codataTypes_getElem?_of_codataCases hcm)
  obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, ⟨hpos⟩⟩ := Destructors.exists_pos (T'.body _) hdm
  have hnd := hd.destructors_nodup ⟨h.1, hT', rfl⟩
  obtain ⟨g, hg⟩ := hgs ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩ ps'' S' hSj
  refine ⟨⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩, ps'', S', g, rfl, hSj, hg, ?_, ?_⟩
  · rw [hgrs]
    exact hgri i j T' d hc p (hpos.grade hnd)
  · simp [hd.destructorArguments h hqp, hc, hpos.arguments hnd]

theorem Signature.Distinct.position : {sig : Signature} → sig.Distinct → {D : Name} →
    {decl : TypeDeclaration} → {T : CodataType decl.sorts decl.grades decl.levels decl.scope} →
    sig.HasCodataType D decl T → {h' : Nat} → decl.codataTypes[h']? = some T →
    sig.position D = some h' := by
  intro _ hd _ decl _ ⟨hm, hT, hD⟩ h' hh
  subst hD
  have hc : decl.names = decl.codataTypes.map (·.name) := by
    rw [decl.names_eq]
    rcases decl.dataTypes_codataTypes with h | h
    · rw [h]; rfl
    · rw [h] at hT; exact nomatch hT
  refine (hd.findSome?_lookup hm (TypeDeclaration.codata_name_mem_names hT)).trans ?_
  simp only [hc]
  exact List.idxOf?_map_of_nodup (TypeDeclaration.codataTypes_nodup (hd.nodup hm)) hh

/-! ## Erased Destructors

A signature erases the destructors of its blocks of propositions when their grades have no use at
run time. -/

/-- The destructors of the codata types of a signature, at an instance that the constraint admits,
of a block of propositions, have grades without use at run time. -/
def Signature.ErasesPropDestructors (sig : Signature) : Prop :=
  ∀ {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope},
    sig.HasCodataType D decl T → ∀ {qs : List Quality} {ps : List Grade}
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps),
      decl.constraint hqp.inst →
      (decl.sort hqp.inst).quality = .prop →
      ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length},
        (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ → p ∈ Mode.oneOne.erased

/-- The quality `s` is `type` at a grade `p` that run time uses, when the quality `prop` asks of `p`
a mode other than `1₁`, as the rules of the fields and of the destructors do. -/
theorem Quality.eq_type_of_not_erased {s : Quality} {p : Grade}
    (hp : s = .prop → p.mode ≠ .oneOne) (hu : p ∉ Mode.oneOne.erased) : s = .type := by
  cases s with
  | type => rfl
  | prop => exact absurd (Mode.oneOne_erased_of_mode_ne (hp rfl)) hu

/-- The quality `prop` asks of a grade a mode other than `1₁`, when a sort of this quality is not
that of a position that run time uses. -/
theorem Quality.mode_ne_of_eq_type {s : Quality} {p : Grade}
    (hu : p ∉ Mode.oneOne.erased → s = .type) (hs : s = .prop) : p.mode ≠ .oneOne :=
  fun h => nomatch hs.symm.trans (hu (Mode.oneOne_not_erased_of_mode_eq h))

end Sic.Core
