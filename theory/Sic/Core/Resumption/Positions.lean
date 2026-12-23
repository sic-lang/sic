module

public import Sic.Core.Nesting.Binding
public import Sic.Core.Resumption

/-!
# Nestings of the Positions of a Resumption

This module relates the nesting at which a term is resumed, whose positions hold what the resumption
does at them, to the nesting whose positions hold the types of the block of the corecursor.
A nesting without new state of a map is the image by `Position.corec` of such a nesting, at which
the resumption keeps the type.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Nesting of the Resumed Term -/

theorem Nesting.source_ofArgs : {Δ : Scope} → (νs : List (Nest Position)) → {e : Scope.Entry} →
    (x : Var Δ e) → Nesting.ofArgs (Nest.sources νs) x = (Nesting.ofArgs νs x).source
  | _ :: _, [], _, .zero | _ :: _, [], _, .succ _ => rfl
  | _ :: _, _ :: _, _, .zero => rfl
  | _ :: _, _ :: νs, _, .succ x => Nesting.source_ofArgs νs x

theorem Nest.source_eq_plain {ν : Nest Position} : ν.source = .plain ↔ ν = .plain := by
  rcases ν with _ | (_ | _) | _ <;> simp [Nest.source, Position.source]

theorem Nesting.source_ofArgs_ne_plain {Δ : Scope} {νs : List (Nest Position)} {e : Scope.Entry}
    {x : Var Δ e} :
    Nesting.ofArgs (Nest.sources νs) x ≠ .plain ↔ Nesting.ofArgs νs x ≠ .plain := by
  rw [Nesting.source_ofArgs, Ne, Nest.source_eq_plain]

theorem Nest.length_sources : (νs : List (Nest Position)) →
    (Nest.sources νs).length = νs.length
  | [] => rfl
  | _ :: νs => congrArg (· + 1) (Nest.length_sources νs)

mutual

theorem Nest.source_corec : (ν : Nest Name) → (ν.map Position.corec).source = ν
  | .plain | .direct _ => rfl
  | .inst νs => congrArg Nest.inst (Nest.sources_corec νs)

theorem Nest.sources_corec : (νs : List (Nest Name)) →
    Nest.sources (Nest.mapList Position.corec νs) = νs
  | [] => rfl
  | ν :: νs => by
    rw [Nest.mapList, Nest.sources, Nest.source_corec ν, Nest.sources_corec νs]

end

mutual

/-- The positions of a nesting whose positions `g` replaces hold the types of the block that those
of `g` hold. -/
theorem Nest.source_bind {β : Type} (g : β → Nest Position) :
    (ν : Nest β) → (ν.bind g).source = ν.bind fun b => (g b).source
  | .plain | .direct _ => rfl
  | .inst νs => by
    have h : (Nest.bindList (fun b => (g b).source) νs).all Nest.isPlain =
        (Nest.bindList g νs).all Nest.isPlain := by
      rw [← Nest.sources_bindList g νs, Nest.all_isPlain_sources]
    rw [Nest.bind, Nest.bind, Nest.ofArgs, Nest.ofArgs, h, ← Nest.sources_bindList g νs]
    split <;> rfl

/-- The positions of nestings whose positions `g` replaces hold the types of the block that those of
`g` hold. -/
theorem Nest.sources_bindList {β : Type} (g : β → Nest Position) :
    (νs : List (Nest β)) →
      Nest.sources (Nest.bindList g νs) = Nest.bindList (fun b => (g b).source) νs
  | [] => rfl
  | ν :: νs => by
    rw [Nest.bindList, Nest.sources, Nest.source_bind g ν, Nest.sources_bindList g νs,
      Nest.bindList]

theorem Nest.all_isPlain_sources : (νs : List (Nest Position)) →
    (Nest.sources νs).all Nest.isPlain = νs.all Nest.isPlain
  | [] => rfl
  | ν :: νs => by
    have h : ν.source.isPlain = ν.isPlain := by
      rcases ν with _ | (_ | _) | _ <;> rfl
    rw [Nest.sources, List.all_cons, List.all_cons, h, Nest.all_isPlain_sources νs]

end

/-! ## Nesting of the Results of a Map -/

variable {names : List Name} {κ : Universe k} {r : Grade}

theorem InstanceArgs.toSubst_targetIn :
    {Γ Δ : Scope} → (Ss : States k Γ) → (νs : List (Nest Position)) → (as : InstanceArgs k Γ Δ) →
      ∀ {e : Scope.Entry} (y : Var Δ e), Nesting.ofArgs νs y = .plain →
        (InstanceArgs.targetIn names κ r Ss νs as).toSubst y = as.toSubst y
  | _, _, _, [], .snoc _ _, _, _, _ => rfl
  | _, _, _, ν :: νs, .snoc as B, _, .zero, hy => by
    show Term.targetIn _ _ _ _ _ ν B = B
    rw [show ν = .plain from hy]
    cases B <;> rfl
  | _, _, Ss, _ :: νs, .snoc as _, _, .succ y, hy => InstanceArgs.toSubst_targetIn Ss νs as y hy

theorem InstanceArgs.toSubst_positionsIn :
    {Γ Δ : Scope} → (Ss : States k Γ) → (νs : List (Nest Name)) → (as : InstanceArgs k Γ Δ) →
      ∀ {e : Scope.Entry} (y : Var Δ e), Nesting.ofArgs νs y = .plain →
        (InstanceArgs.positionsIn names κ r Ss νs as).toSubst y = as.toSubst y
  | _, _, _, [], .snoc _ _, _, _, _ => rfl
  | _, _, _, ν :: νs, .snoc as B, _, .zero, hy => by
    show Term.positionsIn _ _ _ _ _ ν B = B
    rw [show ν = .plain from hy]
    cases B <;> rfl
  | _, _, Ss, _ :: νs, .snoc as _, _, .succ y, hy => InstanceArgs.toSubst_positionsIn Ss νs as y hy

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  (hI : decl.AsMany qs ls ps) (c : decl.CodataCase hI.inst)

/-- The result of a destructor that holds no type of the block has no new state of its map. -/
theorem mapNest_of_plain (hB : c.B.blockNest decl.names = .plain) (νs : List (Nest Position)) :
    hI.mapNest c νs = c.B.nest (fun _ => none)
      (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))) :=
  Term.nest_marks_of_blockNest _ _ (fun _ _ => rfl) _ _ hB

/-- The result of a recursive destructor is a new state of the map. -/
theorem mapNest_of_direct {D : Name} (hB : c.B.blockNest decl.names = .direct D)
    (νs : List (Nest Position)) : hI.mapNest c νs = .direct (.next decl νs) :=
  (Term.nest_marks_of_blockNest_direct _ _ _ hB).1

end TypeDeclaration.AsMany

end Sic.Core
