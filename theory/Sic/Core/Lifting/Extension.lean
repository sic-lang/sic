module

public import Sic.Core.Lifting

/-!
# Liftings Along the Signatures

This module states that the liftings of annex 13 of RFC 36 hold in every signature that has the
entries of theirs: the relations read their signature only by the entries that it has, the
declaration of the type of an instance and that of its lifting, so that a signature that has these
type declarations gives the same premises, as a signature with more entries does, and as the
signature of the meaning does, in which the constants alone change.

A lifting is checked in the signature before it, while a later entry reads it in its own signature,
which has more entries.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig sig' : Signature} {v : Lifting.Variables}

/-! ## Factors

The factors hold in every signature that has the type declarations of theirs, and so in every larger
signature, since they read their signature only by the declarations of the liftings that they name.
-/

mutual

theorem Term.Factor.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig') :
    {k : Nat} → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {B : Term k Γ'} → {π : Grade} →
      Term.Factor sig ρ B π → Term.Factor sig' ρ B π
  | _, _, _, _, _, _, .var hx ts => .var hx ts
  | _, _, _, _, _, _, .inst hb hdecl hD h hqp hds =>
    .inst hb (hs _ hdecl) hD (hs _ h) hqp (hds.ofTypeDeclarations hs)
  | _, _, _, _, _, _, .self hb => .self hb

theorem Destructors.Factor.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig') :
    {k : Nat} → {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List Name} →
      {ds : Destructors k Γ' ns} → {π : Option Grade} → Destructors.Factor sig ρ ds π →
        Destructors.Factor sig' ρ ds π
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hB hds =>
    .cons (hB.ofTypeDeclarations hs) (hds.ofTypeDeclarations hs)

end

theorem Term.Factor.extend (hs : sig ⊆ sig') {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {B : Term k Γ'} {π : Grade} (h : Term.Factor sig ρ B π) : Term.Factor sig' ρ B π :=
  h.ofTypeDeclarations fun _ h' => hs h'

/-! ## Liftings

The liftings of types, of arguments and of destructors hold in every signature that has the type
declarations of theirs, and so in every larger signature. -/

mutual

theorem Term.Lifts.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig') :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
        Term.Lifts sig' v ρ n e A A' m
  | _, _, _, _, _, _, _, _, .var hx hts => .var hx hts
  | _, _, _, _, _, _, _, _, .block hD => .block hD
  | _, _, _, _, _, _, _, _, .inst h hD hn hI hνs hasu has hv hvn hS hL hπ =>
    .inst (hs _ h) hD hn hI hνs hasu (has.ofTypeDeclarations hs) hv hvn hS (hs _ hL)
      (hπ.ofTypeDeclarations hs)

theorem InstanceArgs.Lifts.ofTypeDeclarations
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig → Entry.typeDeclaration decl ∈ sig') :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
        InstanceArgs.Lifts sig' v ρ ns as S ms as'
  | _, _, _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, _, _, _, .lifted has hB =>
    .lifted (has.ofTypeDeclarations hs) (hB.ofTypeDeclarations hs)
  | _, _, _, _, _, _, _, _, _, _, .absent has hB hn => .absent (has.ofTypeDeclarations hs) hB hn

end

theorem Term.Lifts.extend (hs : sig ⊆ sig') {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n : Nest Name}
    {e : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ n e A A' m) : Term.Lifts sig' v ρ n e A A' m :=
  h.ofTypeDeclarations fun _ h' => hs h'

theorem InstanceArgs.Lifts.extend (hs : sig ⊆ sig') {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {ns : List (Nest Name)} {Δ : Scope} {as : InstanceArgs k Γ Δ} {S : List Nat}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (h : InstanceArgs.Lifts sig v ρ ns as S ms as') : InstanceArgs.Lifts sig' v ρ ns as S ms as' :=
  h.ofTypeDeclarations fun _ h' => hs h'

theorem Destructors.Lifts.extend (hs : sig ⊆ sig') {Γ₀ : Scope} {κ : Universe k}
    {names : List Name} {o : Name → (ps : List Parameter) → Term k (Γ₀.extend ps.length)}
    {Γ' : Scope}
    {ρ : Lifting k Γ' Γ₀} {Ξ : Scope} {θ : Subst k Γ₀ Ξ} {ns : List Name} {ds : Destructors k Ξ ns}
    {ns' : List Name} {ds' : Destructors k Γ' ns'}
    (h : Destructors.Lifts sig v κ names o ρ @θ ds ds') :
    Destructors.Lifts sig' v κ names o ρ @θ ds ds' := by
  induction h with
  | nil => exact .nil
  | lifted hB hκ _ ih => exact .lifted (hB.extend hs) hκ ih
  | absent hB hn _ ih => exact .absent hB hn ih

theorem TypeDeclaration.Lifts.extend (hs : sig ⊆ sig') {decl : TypeDeclaration} {F : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (h : decl.Lifts sig F S body) : decl.Lifts sig' F S body :=
  let ⟨T, hT, hn, hb⟩ := h
  ⟨T, hT, hn, fun I => (hb I).extend hs⟩

/-! ## Order of the Liftings

A signature declares its liftings in order when the destructors of each are lifted in the signature
before it: the proofs that follow the liftings that a lifting reads, as the existence of the
recursive results, go by induction on the entries of such a signature. -/

/-- The signature declares each of its liftings after the type and the destructors that it lifts,
this type has no recursive or nested destructor, and the results of its destructors do not hold the
lifting, which is declared after them.
RFC: `\mathsf{order}_{\uparrow}` -/
def Signature.LiftsInOrder (sig : Signature) : Prop :=
  ∀ (pre sig₁ : Signature) (decl : TypeDeclaration) (D : Name) (S : List Nat) (ns : List Name)
    (body : decl.LiftingBody S ns),
    sig = pre ++ .typeDeclaration (decl.lifting D S ns body) :: sig₁ →
      .typeDeclaration decl ∈ sig → D ∈ decl.names →
        .typeDeclaration decl ∈ sig₁ ∧ decl.Lifts sig₁ D S body ∧ decl.PlainCodata D ∧
          ∀ T ∈ decl.codataTypes, T.name = D → ∀ I : Instance decl.sorts decl.grades,
            decl.constraint I → (T.body I).Plain [Lifting.name D S]

theorem Signature.LiftsInOrder.lifts (h : sig.LiftsInOrder) {decl : TypeDeclaration} {D : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hd : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) : decl.Lifts sig D S body := by
  obtain ⟨pre, sig₁, rfl⟩ := List.append_of_mem hL
  exact (h pre sig₁ decl D S ns body rfl hd hD).2.1.extend
    fun _ he => List.mem_append_right _ (List.mem_cons_of_mem _ he)

theorem Signature.LiftsInOrder.plain (h : sig.LiftsInOrder) {decl : TypeDeclaration} {D : Name}
    {S : List Nat} {ns : List Name}
    {body : decl.LiftingBody S ns}
    (hd : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) :
    ∀ T ∈ decl.codataTypes, T.name = D → ∀ I : Instance decl.sorts decl.grades,
      decl.constraint I → (T.body I).Plain [Lifting.name D S] := by
  obtain ⟨pre, sig₁, rfl⟩ := List.append_of_mem hL
  exact (h pre sig₁ decl D S ns body rfl hd hD).2.2.2

/-- The type that a lifting of the signature lifts has no recursive or nested destructor. -/
theorem Signature.LiftsInOrder.plainCodata (h : sig.LiftsInOrder) {decl : TypeDeclaration}
    {D : Name} {S : List Nat} {ns : List Name} {body : decl.LiftingBody S ns}
    (hd : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig) : decl.PlainCodata D := by
  obtain ⟨pre, sig₁, rfl⟩ := List.append_of_mem hL
  exact (h pre sig₁ decl D S ns body rfl hd hD).2.2.1

end Sic.Core
