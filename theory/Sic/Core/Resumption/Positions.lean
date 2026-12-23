module

public import Sic.Core.Nesting.Binding
public import Sic.Core.Resumption
import Sic.Core.Substitution.Nesting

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

theorem Nest.eq_of_map_corec {ν ν' : Nest Name} (h : ν.map Position.corec = ν'.map .corec) :
    ν = ν' := by
  rw [← Nest.source_corec ν, h, Nest.source_corec]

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

/-! ## Type of the Resumption -/

variable {names : List Name} {κ : Universe k} {r : Grade}

mutual

theorem Term.targetIn_corec {χ : Grade} : {Γ : Scope} → (Ss : States k Γ) → (ν : Nest Name) →
    (T : Term k Γ) → T.targetIn names κ r χ Ss (ν.map .corec) = T
  | _, _, .plain, _ | _, _, .direct _, _ => by simp only [Nest.map, Term.targetIn]
  | _, Ss, .inst νs, .inst _ _ _ _ as => by
    simp only [Nest.map, Term.targetIn]
    rw [InstanceArgs.targetIn_corec Ss νs as]
  | _, _, .inst _, .var .. | _, _, .inst _, .sort _ | _, _, .inst _, .const ..
  | _, _, .inst _, .ctor .. | _, _, .inst _, .recursor .. | _, _, .inst _, .obs ..
  | _, _, .inst _, .corec .. | _, _, .inst _, .equality .. | _, _, .inst _, .refl ..
  | _, _, .inst _, .transp .. | _, _, .inst _, .propExt .. | _, _, .inst _, .coind .. => by
    simp only [Nest.map, Term.targetIn]

theorem InstanceArgs.targetIn_corec : {Γ Δ : Scope} → (Ss : States k Γ) →
    (νs : List (Nest Name)) → (as : InstanceArgs k Γ Δ) →
      as.targetIn names κ r Ss (Nest.mapList .corec νs) = as
  | _, _, _, [], _ => by simp only [Nest.mapList, InstanceArgs.targetIn]
  | _, _, _, _ :: _, .nil => by simp only [Nest.mapList, InstanceArgs.targetIn]
  | _, _, Ss, ν :: νs, .snoc as B => by
    simp only [Nest.mapList, InstanceArgs.targetIn]
    rw [InstanceArgs.targetIn_corec Ss νs as, Term.targetIn_corec _ ν B]

end

/-! ## Nesting of the Results of a Map -/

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

theorem mapNest_corec_of_plain (hB : c.B.blockNest decl.names = .plain) (νs : List (Nest Name)) :
    hI.mapNest c (Nest.mapList .corec νs) = (c.B.nest (fun _ => none)
      (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs)))).map .corec :=
  (hI.mapNest_of_plain c hB _).trans (Term.nest_map Position.corec (fun _ => none)
    (Nesting.liftN_map _ _ (c.hd.nesting_map _ (Nesting.ofArgs_map _ νs))) c.B).symm

/-- The result of a recursive destructor is a new state of the map. -/
theorem mapNest_of_direct {D : Name} (hB : c.B.blockNest decl.names = .direct D)
    (νs : List (Nest Position)) : hI.mapNest c νs = .direct (.next decl νs) :=
  (Term.nest_marks_of_blockNest_direct _ _ _ hB).1

theorem mapOwnership_of_plain (hB : c.B.blockNest decl.names = .plain) :
    hI.mapOwnership c = Grade.one := by
  rw [mapOwnership, hB]

end TypeDeclaration.AsMany

end Sic.Core
