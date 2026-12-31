module

public import Sic.Core.Reduction
public import Sic.Core.Substitution.Closed

/-!
# Interpretation of the Constants

This module defines the interpretation of the constants and the levels without variables of annex 21
of RFC 36, on which the meaning computes its closed terms.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Interpretation of the Constants

The meaning computes each constant to its interpretation `ι(c)`: it computes in the signature whose
constants become definitions with these bodies, so that it has a single reduction, that of the
conversion. -/

/-- `ι`: an interpretation, which gives each constant a body, for each instance of its sort and
grade variables. -/
abbrev Interpretation : Type :=
  (c : ConstantDeclaration) → Instance c.sorts c.grades → Term c.levels []

/-- The entry `ℰ` in which a constant becomes the definition whose body is its interpretation. -/
def Entry.interpret (ι : Interpretation) : Entry → Entry
  | .constantDeclaration c =>
    .constantDefinition
      ⟨c.name, c.sorts, c.levels, c.grades, c.mode, c.ownership, c.type, c.sort, ι c⟩
  | ℰ => ℰ

/-- The signature `Σ` in which each constant becomes the definition whose body is its
interpretation.
RFC: `\mathsf{interpret}_\Sigma` -/
def Signature.interpret (ι : Interpretation) (sig : Signature) : Signature :=
  sig.map (Entry.interpret ι)

/-- The interpretation of the constants keeps the declarations of the types. -/
theorem Signature.mem_interpret_typeDeclaration {sig : Signature} {ι : Interpretation}
    {decl : TypeDeclaration} :
    .typeDeclaration decl ∈ sig.interpret ι ↔ .typeDeclaration decl ∈ sig := by
  refine ⟨fun h => ?_, List.mem_map_of_mem (f := Entry.interpret ι)⟩
  obtain ⟨e, he, h⟩ := List.mem_map.1 h
  cases e <;> cases h
  exact he

theorem Signature.HasCodataType.interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) : (sig.interpret ι).HasCodataType D decl T :=
  ⟨List.mem_map_of_mem (f := Entry.interpret ι) h.1, h.2⟩

theorem Signature.HasDataType.interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) : (sig.interpret ι).HasDataType D decl T :=
  ⟨List.mem_map_of_mem (f := Entry.interpret ι) h.1, h.2⟩

theorem Signature.HasCodataType.of_interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : (sig.interpret ι).HasCodataType D decl T) : sig.HasCodataType D decl T :=
  ⟨Signature.mem_interpret_typeDeclaration.1 h.1, h.2⟩

theorem Signature.HasDataType.of_interpret {sig : Signature} {ι : Interpretation} {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : (sig.interpret ι).HasDataType D decl T) : sig.HasDataType D decl T :=
  ⟨Signature.mem_interpret_typeDeclaration.1 h.1, h.2⟩

theorem Term.SameHead.interpret_iff {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {κ : Universe k} {T₁ T₂ : Term k Γ} :
    Term.SameHead (sig.interpret ι) κ T₁ T₂ ↔ Term.SameHead sig κ T₁ T₂ := by
  constructor
  · intro h
    cases h with
    | sort hl => exact .sort hl
    | data h hI₁ hI₂ hs₁ hs₂ hκ => exact .data h.of_interpret hI₁ hI₂ hs₁ hs₂ hκ
    | codata h hI₁ hI₂ hs₁ hs₂ hκ => exact .codata h.of_interpret hI₁ hI₂ hs₁ hs₂ hκ
  · intro h
    cases h with
    | sort hl => exact .sort hl
    | data h hI₁ hI₂ hs₁ hs₂ hκ => exact .data h.interpret hI₁ hI₂ hs₁ hs₂ hκ
    | codata h hI₁ hI₂ hs₁ hs₂ hκ => exact .codata h.interpret hI₁ hI₂ hs₁ hs₂ hκ

/-- The canonical forms read the declared types of the signature only, which the interpretation
keeps, while a neutral term may be stuck on a constant, which it unfolds. -/
theorem Canonical.interpret {sig : Signature} {ι : Interpretation} {k : Nat} {Γ : Scope}
    {t : Term k Γ} (h : Canonical sig t) : Canonical (sig.interpret ι) t := by
  cases h with
  | sort => exact .sort _
  | inst => exact .inst ..
  | ctor => exact .ctor ..
  | corec => exact .corec ..
  | equality => exact .equality ..
  | cast hκ₀ hκ hT h₁ h₂ hh =>
    exact .cast hκ₀ hκ hT.interpret h₁ h₂ (Term.SameHead.interpret_iff.2 hh)

/-- `t ⇓ v` in the meaning: the closed term `t` computes to the canonical term `v`, each constant
computing to its interpretation. -/
def Computesι (sig : Signature) (ι : Interpretation) (t v : Term 0 []) : Prop :=
  Computes (sig.interpret ι) t v

/-! ## Levels Without Variables

The levels of a closed term need not be numerals, since an instance of a definition may give `l ⊔ 0`
to its body, so that the meaning instantiates the level variables by numerals, `[η]`, and relates
the sorts and the instances by the values of their levels. -/

/-- The level without variables whose value is `n`, written as this number.
RFC: `\mathsf{numeral}_l` -/
def Level.ofNat {k : Nat} : Nat → Level k
  | 0 => .zero
  | n + 1 => .succ (Level.ofNat n)

/-- The value of a level without variables. -/
def Level.closedValue (l : Level 0) : Nat := l.value Fin.elim0

/-- `l[η]`: the level `l` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Level.atLevels {k : Nat} (η : Fin k → Nat) (l : Level k) : Level 0 :=
  l.subst fun i => .ofNat (η i)

@[simp] theorem Level.subst_ofNat {k : Nat} (ρ : Fin k → Nat) :
    (Level.subst fun i => (.ofNat (ρ i) : Level 0)) = Level.atLevels ρ :=
  rfl

theorem Level.length_atLevels {k n : Nat} (ρ : Fin k → Nat) {ls : List (Level k)}
    (hl : ls.length = n) : (ls.map (Level.atLevels ρ)).length = n :=
  (List.length_map _).trans hl

/-- The levels of an instance at values of their level variables are still as many as the level
variables of the declaration. -/
theorem TypeDeclaration.AsMany.atLevels {decl : TypeDeclaration} {k : Nat} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (ρ : Fin k → Nat) :
    decl.AsMany qs (ls.map (Level.atLevels ρ)) ps :=
  ⟨hI.toAsMany, Level.length_atLevels ρ hI.levels⟩

/-- The levels of an instance at values of their level variables are the levels at these values. -/
theorem TypeDeclaration.AsMany.levelSubst_atLevels {decl : TypeDeclaration} {k : Nat}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (ρ : Fin k → Nat) : (hI.atLevels ρ).levelSubst = fun i => (hI.levelSubst i).atLevels ρ :=
  List.getFin_map _ _ _

/-- `t[η]`: the term `t` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Term.atLevels {k : Nat} {Γ : Scope} (η : Fin k → Nat) (t : Term k Γ) : Term 0 Γ :=
  t.substLevels fun i => .ofNat (η i)

/-- A term without level variables is itself at every value of them. -/
theorem Term.atLevels_closed {Γ : Scope} (t : Term 0 Γ) (ρ : Fin 0 → Nat) : t.atLevels ρ = t := by
  rw [Term.atLevels, show (fun i => Level.ofNat (ρ i)) = Level.var from funext fun i => i.elim0,
    Term.substLevels_var]

theorem Term.atLevels_rename_subst_append {k n : Nat} {Γ Γ' : Scope} (B : Term k (Γ.extend n))
    (ρ : Fin k → Nat) (β : Ren Γ' Γ) (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] n)) :
    ((B.rename (Ren.liftN n β)).atLevels ρ).subst (Subst.append θ τ) =
      (B.atLevels ρ).subst (Subst.append (fun x => θ (β x)) τ) := by
  rw [Term.atLevels, Term.substLevels_rename]
  exact Term.subst_rename_of (Subst.append_liftN_rename β (fun _ => rfl) τ) _

/-- `Γ[η]`: the context `Γ` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Context.atLevels {k : Nat} {Γ : Scope} (η : Fin k → Nat) (ctx : Context k Γ) : Context 0 Γ :=
  ctx.substLevels fun i => .ofNat (η i)

/-- `t̄[η]`: the arguments `t̄` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Args.atLevels {k : Nat} {Γ : Scope} {ps : List Parameter} (η : Fin k → Nat) (ts : Args k Γ ps) :
    Args 0 Γ ps :=
  ts.substLevels fun i => .ofNat (η i)

/-- `ā[η]`: the arguments `ā` of an instance in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def InstanceArgs.atLevels {k : Nat} {Γ Δ : Scope} (η : Fin k → Nat) (as : InstanceArgs k Γ Δ) :
    InstanceArgs 0 Γ Δ :=
  as.substLevels fun i => .ofNat (η i)

/-- `C̄[η]`: the motives `C̄` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Motives.atLevels {k : Nat} {Γ : Scope} (η : Fin k → Nat) (Cs : Motives k Γ) : Motives 0 Γ :=
  Cs.substLevels fun i => .ofNat (η i)

/-- `ū[η]`: the branches `ū` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Branches.atLevels {k : Nat} {Γ : Scope} (η : Fin k → Nat) (us : Branches k Γ) :
    Branches 0 Γ :=
  us.substLevels fun i => .ofNat (η i)

theorem Term.atLevels_inst {k : Nat} {Γ Δ : Scope} (ρ : Fin k → Nat) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ) :
    (Term.inst D qs ls ps as).atLevels ρ =
      .inst D qs (ls.map (Level.atLevels ρ)) ps (as.atLevels ρ) :=
  rfl

/-- `κ[η]`: the sort `κ` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Universe.atLevels {k : Nat} (η : Fin k → Nat) (κ : Universe k) : Universe 0 :=
  κ.substLevels fun i => .ofNat (η i)

/-- `Θ[η]`: the telescope `Θ` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Telescope.atLevels {k : Nat} {Γ : Scope} {ps : List Parameter} (η : Fin k → Nat)
    (Θ : Telescope k Γ ps) : Telescope 0 Γ ps :=
  Θ.substLevels fun i => .ofNat (η i)

theorem Telescope.atLevels_rename_subst {k : Nat} {Γ Γ' : Scope} {ps : List Parameter}
    (Θ : Telescope k Γ ps) (ρ : Fin k → Nat) (β : Ren Γ' Γ) (θ : Subst 0 [] Γ') :
    ((Θ.rename β).atLevels ρ).subst θ = (Θ.atLevels ρ).subst (fun x => θ (β x)) := by
  rw [Telescope.atLevels, Telescope.substLevels_rename]
  exact Telescope.subst_rename_of (fun _ => rfl) _

theorem Term.atLevels_rename_subst {k : Nat} {Γ Γ' : Scope} (A : Term k Γ) (ρ : Fin k → Nat)
    (β : Ren Γ' Γ) (θ : Subst 0 [] Γ') :
    ((A.rename β).atLevels ρ).subst θ = (A.atLevels ρ).subst (fun x => θ (β x)) := by
  rw [Term.atLevels, Term.substLevels_rename]
  exact Term.subst_rename_of (fun _ => rfl) _

theorem Args.atLevels_rename_subst {k : Nat} {Γ Γ' : Scope} {ps : List Parameter}
    (ts : Args k Γ ps) (ρ : Fin k → Nat) (β : Ren Γ' Γ) (θ : Subst 0 [] Γ') :
    ((ts.rename β).atLevels ρ).subst θ = (ts.atLevels ρ).subst (fun x => θ (β x)) := by
  rw [Args.atLevels, Args.substLevels_rename]
  exact Args.subst_rename_of (fun _ => rfl) _

theorem InstanceArgs.atLevels_rename_subst {k : Nat} {Γ Γ' Δ : Scope}
    (as : InstanceArgs k Γ Δ) (ρ : Fin k → Nat) (β : Ren Γ' Γ) (θ : Subst 0 [] Γ') :
    ((as.rename β).atLevels ρ).subst θ = (as.atLevels ρ).subst (fun x => θ (β x)) := by
  rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
  exact InstanceArgs.subst_rename_of (fun _ => rfl) _

/-- `d̄[η]`: the destructors `d̄` in which each level variable `i` has the value `η i`.
RFC: `\mathsf{inst}_\eta` -/
def Destructors.atLevels {k : Nat} {Γ : Scope} {ns : List Name} (η : Fin k → Nat)
    (ds : Destructors k Γ ns) : Destructors 0 Γ ns :=
  ds.substLevels fun i => .ofNat (η i)

end Sic.Core
