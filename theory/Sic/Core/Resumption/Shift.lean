module

public import Sic.Core.Resumption

/-!
# Shift of the Resumed Nestings

This module proves that the resumed nesting that a signature computes for a type commutes with the
shift of the resumed nestings of its variables below one more map, `ResumedNest.shift`: the resumed
nesting of a type below a map is the shift of the one out of it, and it names no map beyond those
that the resumed nestings of its variables name.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Exchange of the Shifts -/

mutual

/-- Two shifts exchange, the outer one being one map further once the inner one is done. -/
theorem ResumedNest.shift_shift {c d : Nat} (h : c ≤ d) :
    (ϰ : ResumedNest) → (ϰ.shift c).shift (d + 1) = (ϰ.shift d).shift c
  | .plain | .direct _ => rfl
  | .codata ds j =>
    congrArg (ResumedNest.codata · j) (ResumedNestCases.shift_shift (Nat.succ_le_succ h) ds)
  | .data cs j =>
    congrArg (ResumedNest.data · j) (ResumedNestCtors.shift_shift (Nat.succ_le_succ h) cs)
  | .self i j => by
    simp only [ResumedNest.shift, ResumedNest.self.injEq, and_true]
    by_cases hc : i < c
    · have hd : i < d := Nat.lt_of_lt_of_le hc h
      simp only [hc, hd, Nat.lt_succ_of_lt hd, ↓reduceIte]
    · have hc' : ¬i + 1 < c := fun h' => hc (Nat.lt_of_succ_lt h')
      by_cases hd : i < d
      · simp only [hc, hd, Nat.succ_lt_succ hd, ↓reduceIte]
      · have hd' : ¬i + 1 < d + 1 := fun h' => hd (Nat.lt_of_succ_lt_succ h')
        simp only [hc, hc', hd, hd', ↓reduceIte]

theorem ResumedNestCases.shift_shift {c d : Nat} (h : c ≤ d) :
    (ds : ResumedNestCases) → (ds.shift c).shift (d + 1) = (ds.shift d).shift c
  | .nil => rfl
  | .cons _ _ ϰ ds => by
    simp only [ResumedNestCases.shift, ResumedNest.shift_shift h ϰ,
      ResumedNestCases.shift_shift h ds]

theorem ResumedNestCtors.shift_shift {c d : Nat} (h : c ≤ d) :
    (cs : ResumedNestCtors) → (cs.shift c).shift (d + 1) = (cs.shift d).shift c
  | .nil => rfl
  | .cons _ fs cs => by
    simp only [ResumedNestCtors.shift, ResumedNestFields.shift_shift h fs,
      ResumedNestCtors.shift_shift h cs]

theorem ResumedNestFields.shift_shift {c d : Nat} (h : c ≤ d) :
    (fs : ResumedNestFields) → (fs.shift c).shift (d + 1) = (fs.shift d).shift c
  | .nil => rfl
  | .cons _ ϰ fs => by
    simp only [ResumedNestFields.shift, ResumedNest.shift_shift h ϰ,
      ResumedNestFields.shift_shift h fs]

end

theorem ResumedNest.isPlain_shift (c : Nat) (ϰ : ResumedNest) :
    (ϰ.shift c).isPlain = ϰ.isPlain := by
  cases ϰ <;> rfl

theorem ResumedNest.all_isPlain_shift (c : Nat) :
    (ϰs : List ResumedNest) → (ϰs.map (·.shift c)).all ResumedNest.isPlain =
      ϰs.all ResumedNest.isPlain
  | [] => rfl
  | ϰ :: ϰs => by
    rw [List.map_cons, List.all_cons, List.all_cons, ϰ.isPlain_shift,
      ResumedNest.all_isPlain_shift c ϰs]

/-! ## Shift of the Nestings of the Variables -/

theorem ResumedNesting.shift_lift {Γ : Scope} {e₀ : Scope.Entry} (Λ : ResumedNesting Γ) (c : Nat) :
    @ResumedNesting.shift (e₀ :: Γ) (ResumedNesting.lift Λ) c =
      @ResumedNesting.lift Γ e₀ (ResumedNesting.shift Λ c) :=
  ResumedNesting.ext fun x => by cases x <;> rfl

theorem ResumedNesting.shift_liftN (c : Nat) :
    (n : Nat) → {Γ : Scope} → (Λ : ResumedNesting Γ) →
      @ResumedNesting.shift (Γ.extend n) (ResumedNesting.liftN n Λ) c =
        @ResumedNesting.liftN Γ n (ResumedNesting.shift Λ c)
  | 0, _, _ => rfl
  | n + 1, Γ, Λ => (ResumedNesting.shift_liftN c n (ResumedNesting.lift Λ)).trans
      (congrArg (fun Λ : ResumedNesting (.var :: Γ) => @ResumedNesting.liftN _ n @Λ)
        (ResumedNesting.shift_lift Λ c))

theorem ResumedNesting.shift_ofArgs (c : Nat) {Δ : Scope} (ϰs : List ResumedNest) :
    @ResumedNesting.shift Δ (ResumedNesting.ofArgs ϰs) c =
      @ResumedNesting.ofArgs Δ (ϰs.map (·.shift c)) :=
  ResumedNesting.ext fun x => of_var ϰs x
where
  of_var : {Δ : Scope} → (ϰs : List ResumedNest) → ∀ {e : Scope.Entry} (x : Var Δ e),
      (ResumedNesting.ofArgs ϰs x).shift c = ResumedNesting.ofArgs (ϰs.map (·.shift c)) x
    | _ :: _, [], _, _ => rfl
    | _ :: _, _ :: _, _, .zero => rfl
    | _ :: _, _ :: ϰs, _, .succ x => of_var ϰs x

theorem Destructors.Pos.resumedNesting_shift {d : Name} {p q ς : Grade} {ps : List Parameter}
    {c : Nat} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      (Λ : ResumedNesting Γ) →
        (hpos.resumedNesting (ResumedNesting.shift Λ c) : ResumedNesting Ξ) =
          @ResumedNesting.shift Ξ (hpos.resumedNesting Λ) c
  | _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, _, _, _, _, _, .there hpos, Λ => by
    have h := hpos.resumedNesting_shift (c := c) (ResumedNesting.lift Λ)
    rw [ResumedNesting.shift_lift] at h
    exact h

/-! ## Shift of the Nesting of a Type -/

/-- The maps commute with the shift of the resumed nestings of the arguments. -/
def ResumedMaps.Shifts (maps : ResumedMaps) : Prop :=
  ∀ (D : Name) (qs : List Quality) (ps : List Grade) (ϰs : List ResumedNest) (c : Nat),
    (maps D qs ps ϰs).shift c = maps D qs ps (ϰs.map (·.shift c))

section

variable {maps : ResumedMaps} {mark mark' : Name → Option ResumedNest} {c : Nat}

mutual

theorem Term.shift_resumedNest (hm : maps.Shifts) (hk : ∀ D, (mark D).map (·.shift c) = mark' D) :
    {Γ : Scope} → (Λ : ResumedNesting Γ) → (A : Term k Γ) →
      (A.resumedNest maps mark Λ).shift c = A.resumedNest maps mark' (Λ.shift c)
  | _, _, .var _ _ => rfl
  | _, Λ, .inst D _ _ _ as => by
    simp only [Term.resumedNest, ← hk D, ← InstanceArgs.shift_resumedNests hm hk Λ as,
      ResumedNest.all_isPlain_shift]
    cases mark D with
    | some _ => rfl
    | none =>
      simp only [Option.map_none]
      split
      · rfl
      · exact hm _ _ _ _ _
  | _, _, .sort _ | _, _, .const .. | _, _, .ctor .. | _, _, .recursor .. | _, _, .obs ..
  | _, _, .corec .. | _, _, .equality .. | _, _, .refl .. | _, _, .transp .. | _, _, .propExt ..
  | _, _, .coind .. => rfl

theorem InstanceArgs.shift_resumedNests (hm : maps.Shifts)
    (hk : ∀ D, (mark D).map (·.shift c) = mark' D) :
    {Γ Δ : Scope} → (Λ : ResumedNesting Γ) → (as : InstanceArgs k Γ Δ) →
      (as.resumedNests maps mark Λ).map (·.shift c) = as.resumedNests maps mark' (Λ.shift c)
  | _, _, _, .nil => rfl
  | _, _, Λ, .snoc as B => by
    rw [InstanceArgs.resumedNests, InstanceArgs.resumedNests, List.map_cons,
      Term.shift_resumedNest hm hk _ B, InstanceArgs.shift_resumedNests hm hk Λ as,
      ResumedNesting.shift_liftN]

end

/-- The resumed nesting, below the map of a block, of a type that holds no type of the block is the
shift of the one out of this map. -/
theorem Term.resumedNest_recursions (hm : maps.Shifts) {names : List Name} {Γ : Scope}
    (Λ : ResumedNesting Γ) {A : Term k Γ} (h : A.blockNest names = .plain) :
    A.resumedNest maps (ResumedNest.recursions names) (Λ.shift) =
      (A.resumedNest maps (fun _ => none) Λ).shift := by
  rw [Term.resumedNest_marks_of_blockNest _ (fun _ _ => rfl) _ A h,
    Term.shift_resumedNest (mark' := fun _ => none) hm (fun _ => rfl)]

theorem Destructors.shift_resultResumedNest (hm : maps.Shifts)
    (hk : ∀ D, (mark D).map (·.shift c) = mark' D) (d : Name) :
    {Γ : Scope} → {ns : List Name} → (Λ : ResumedNesting Γ) → (ds : Destructors k Γ ns) →
      (ds.resultResumedNest maps mark Λ d).shift c = ds.resultResumedNest maps mark' (Λ.shift c) d
  | _, _, _, .nil => rfl
  | _, _, Λ, .cons _ _ _ _ B _ _ ds => by
    simp only [Destructors.resultResumedNest]
    split
    · rw [Term.shift_resumedNest hm hk _ B, ResumedNesting.shift_liftN]
    · rw [Destructors.shift_resultResumedNest hm hk d _ ds, ResumedNesting.shift_lift]

theorem Telescope.shift_resumedNestFields (hm : maps.Shifts)
    (hk : ∀ D, (mark D).map (·.shift c) = mark' D) :
    {Γ : Scope} → {ps : List Parameter} → (Λ : ResumedNesting Γ) → (Θ : Telescope k Γ ps) →
      (Θ.resumedNestFields maps mark Λ).shift c = Θ.resumedNestFields maps mark' (Λ.shift c)
  | _, _, _, .nil => rfl
  | _, _, Λ, .cons _ _ A Θ => by
    simp only [Telescope.resumedNestFields, ResumedNestFields.shift]
    rw [Term.shift_resumedNest hm hk _ A, Telescope.shift_resumedNestFields hm hk _ Θ,
      ResumedNesting.shift_lift]

/-- A shift past the map of a block keeps the types of this block. -/
theorem ResumedNest.shift_recursions (names : List Name) (c : Nat) (D : Name) :
    (ResumedNest.recursions names D).map (·.shift (c + 1)) = ResumedNest.recursions names D := by
  by_cases hD : D ∈ names <;> simp only [Nest.marks, hD, ↓reduceIte] <;> rfl

end

/-! ## Shift of the Maps of a Signature -/

section

variable {maps : ResumedMaps} {decl : TypeDeclaration} {qs : List Quality} {ps : List Grade}

theorem TypeDeclaration.shift_resumedNestCases (hm : maps.Shifts)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (ϰs : List ResumedNest) (c : Nat) :
    (cs : List (Nat × CodataType decl.sorts decl.grades decl.levels decl.scope × Name)) →
      (decl.resumedNestCases maps hqp ϰs cs).shift (c + 1) =
        decl.resumedNestCases maps hqp (ϰs.map (·.shift (c + 1))) cs
  | [] => rfl
  | _ :: cs => by
    simp only [TypeDeclaration.resumedNestCases, ResumedNestCases.shift]
    rw [Destructors.shift_resultResumedNest hm (ResumedNest.shift_recursions _ c),
      ResumedNesting.shift_ofArgs, TypeDeclaration.shift_resumedNestCases hm hqp ϰs c cs]

theorem TypeDeclaration.shift_resumedNestCtors (hm : maps.Shifts)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (ϰs : List ResumedNest) (c : Nat) :
    (cs : List (Nat × DataType decl.sorts decl.grades decl.levels decl.scope ×
      Constructor decl.sorts decl.grades decl.levels decl.scope)) →
      (decl.resumedNestCtors maps hqp ϰs cs).shift (c + 1) =
        decl.resumedNestCtors maps hqp (ϰs.map (·.shift (c + 1))) cs
  | [] => rfl
  | _ :: cs => by
    simp only [TypeDeclaration.resumedNestCtors, ResumedNestCtors.shift]
    rw [Telescope.shift_resumedNestFields hm (ResumedNest.shift_recursions _ c),
      ResumedNesting.shift_ofArgs, TypeDeclaration.shift_resumedNestCtors hm hqp ϰs c cs]

theorem TypeDeclaration.shift_resumedMap (hm : maps.Shifts)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (D : Name) (ϰs : List ResumedNest)
    (c : Nat) :
    (decl.resumedMap maps hqp D ϰs).shift c =
      decl.resumedMap maps hqp D (ϰs.map (·.shift c)) := by
  have hs : (ϰs.map (·.shift)).map (·.shift (c + 1)) = (ϰs.map (·.shift c)).map (·.shift) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun ϰ _ => ϰ.shift_shift (Nat.zero_le c)
  unfold TypeDeclaration.resumedMap
  split
  · rw [ResumedNest.shift, TypeDeclaration.shift_resumedNestCtors hm hqp, hs]
  · rw [ResumedNest.shift, TypeDeclaration.shift_resumedNestCases hm hqp, hs]

end

/-- The maps of a signature commute with the shift of the resumed nestings of the arguments. -/
theorem Signature.shifts_resumedMaps : (sig : Signature) → (Signature.resumedMaps sig).Shifts
  | [], _, _, _, _, _ => rfl
  | e :: sig, D, qs, ps, ϰs, c => by
    simp only [Signature.resumedMaps]
    split
    · exact TypeDeclaration.shift_resumedMap (Signature.shifts_resumedMaps sig) _ D ϰs c
    · exact Signature.shifts_resumedMaps sig D qs ps ϰs c

/-- The resumed nesting of an instance holds the types of the blocks of as many maps around it as
those of its arguments. -/
theorem Signature.closedAt_resumedMaps (sig : Signature) {D : Name} {qs : List Quality}
    {ps : List Grade} {ϰs : List ResumedNest} {c : Nat} (h : ∀ ϰ ∈ ϰs, ϰ.ClosedAt c) :
    (sig.resumedMaps D qs ps ϰs).ClosedAt c := by
  rw [ResumedNest.ClosedAt, sig.shifts_resumedMaps]
  exact congrArg _ ((List.map_congr_left h).trans (List.map_id _))

/-! ## Cases of the Shifted Resumed Nestings -/

theorem ResumedNestCases.get_shift (d : Nat) :
    (ds : ResumedNestCases) → (i : Nat) →
      (ds.shift d).get i = (ds.get i).map fun x => (x.1, x.2.1, x.2.2.shift d)
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ ds, i + 1 => ds.get_shift d i

theorem ResumedNestCtors.get_shift (d : Nat) :
    (cs : ResumedNestCtors) → (i : Nat) →
      (cs.shift d).get i = (cs.get i).map fun x => (x.1, x.2.shift d)
  | .nil, _ => rfl
  | .cons _ _ _, 0 => rfl
  | .cons _ _ cs, i + 1 => cs.get_shift d i

theorem ResumedNestCases.shift_of_get (ds : ResumedNestCases) {d : Nat} (h : ds.shift d = ds)
    {i j : Nat} {p : Grade} {ϰ : ResumedNest} (hϰ : ds.get i = some (j, p, ϰ)) :
    ϰ.shift d = ϰ := by
  have h' := ds.get_shift d i
  rw [h, hϰ] at h'
  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj h')).2).2.symm

theorem ResumedNestCtors.shift_of_get (cs : ResumedNestCtors) {d : Nat} (h : cs.shift d = cs)
    {i j : Nat} {fs : ResumedNestFields} (hfs : cs.get i = some (j, fs)) : fs.shift d = fs := by
  have h' := cs.get_shift d i
  rw [h, hfs] at h'
  exact (Prod.mk.inj (Option.some.inj h')).2.symm

/-- A resumed nesting that names no map around it is closed below any maps. -/
theorem ResumedNest.ClosedAt.mono {ϰ : ResumedNest} (h : ϰ.ClosedAt 0) : (c : Nat) → ϰ.ClosedAt c
  | 0 => h
  | c + 1 => by
    have h' := ϰ.shift_shift (Nat.zero_le c)
    rw [show ϰ.shift 0 = ϰ from h, show ϰ.shift c = ϰ from h.mono c] at h'
    exact h'.trans h

end Sic.Core
