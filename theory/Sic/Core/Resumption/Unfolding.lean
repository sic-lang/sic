module

public import Sic.Core.Resumption

/-!
# Unfolding of the Resumed Nestings

This module defines the resumed nesting that a resumed nesting below a map becomes out of this map,
where the resumed nesting of each type of the block of the map replaces it, and states how it
commutes with the shift of the resumed nestings below one more map.
A resumption that crosses a map unfolds its resumptions in the same way, `Resumption.unfold`, when
it evaluates the values below this map.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Unfolding -/

mutual

/-- The resumed nesting `ϰ` out of the nearest of the maps around it: a type of the block of this
map becomes its resumed nesting in `maps`, where `d` counts the maps of `ϰ` itself that have been
crossed. -/
def ResumedNest.unfold (maps : Nat → ResumedNest) (ϰ : ResumedNest) (d : Nat := 0) : ResumedNest :=
  match ϰ with
  | .plain => .plain
  | .direct j => .direct j
  | .codata ds j => .codata (ResumedNestCases.unfold maps ds (d + 1)) j
  | .data cs j => .data (ResumedNestCtors.unfold maps cs (d + 1)) j
  | .self i j => if i < d then .self i j else if i = d then maps j else .self (i - 1) j

/-- `ResumedNest.unfold` of the result of each destructor. -/
def ResumedNestCases.unfold (maps : Nat → ResumedNest) (ds : ResumedNestCases) (d : Nat) :
    ResumedNestCases :=
  match ds with
  | .nil => .nil
  | .cons j p ϰ ds => .cons j p (ResumedNest.unfold maps ϰ d) (ResumedNestCases.unfold maps ds d)

/-- `ResumedNest.unfold` of the fields of each constructor. -/
def ResumedNestCtors.unfold (maps : Nat → ResumedNest) (cs : ResumedNestCtors) (d : Nat) :
    ResumedNestCtors :=
  match cs with
  | .nil => .nil
  | .cons j fs cs =>
    .cons j (ResumedNestFields.unfold maps fs d) (ResumedNestCtors.unfold maps cs d)

/-- `ResumedNest.unfold` of each field. -/
def ResumedNestFields.unfold (maps : Nat → ResumedNest) (fs : ResumedNestFields) (d : Nat) :
    ResumedNestFields :=
  match fs with
  | .nil => .nil
  | .cons p ϰ fs => .cons p (ResumedNest.unfold maps ϰ d) (ResumedNestFields.unfold maps fs d)

end

theorem ResumedNestCases.get_unfold (maps : Nat → ResumedNest) (d : Nat) :
    (ds : ResumedNestCases) → (i : Nat) →
      (ds.unfold maps d).get i = (ds.get i).map fun x => (x.1, x.2.1, x.2.2.unfold maps d)
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ ds, i + 1 => ds.get_unfold maps d i

theorem ResumedNestCtors.get_unfold (maps : Nat → ResumedNest) (d : Nat) :
    (cs : ResumedNestCtors) → (i : Nat) →
      (cs.unfold maps d).get i = (cs.get i).map fun x => (x.1, x.2.unfold maps d)
  | .nil, _ => rfl
  | .cons _ _ _, 0 => rfl
  | .cons _ _ cs, i + 1 => cs.get_unfold maps d i

/-! ## Exchange with the Shifts -/

variable {maps : Nat → ResumedNest}

mutual

/-- A resumed nesting below one more map unfolds to itself out of this map. -/
theorem ResumedNest.shift_unfold : (ϰ : ResumedNest) → (d : Nat := 0) →
    (ϰ.shift d).unfold maps d = ϰ
  | .plain, _ | .direct _, _ => rfl
  | .codata ds j, d => congrArg (ResumedNest.codata · j) (ds.shift_unfold (d + 1))
  | .data cs j, d => congrArg (ResumedNest.data · j) (cs.shift_unfold (d + 1))
  | .self i j, d => by
    simp only [ResumedNest.shift]
    by_cases h : i < d
    · simp only [h, ↓reduceIte, ResumedNest.unfold]
    · have h₁ : ¬i + 1 < d := fun h' => h (Nat.lt_of_succ_lt h')
      have h₂ : ¬i + 1 = d := fun h' => h (h' ▸ Nat.lt_succ_self i)
      simp only [h, h₁, h₂, ↓reduceIte, ResumedNest.unfold, Nat.add_sub_cancel]

theorem ResumedNestCases.shift_unfold : (ds : ResumedNestCases) → (d : Nat) →
    (ds.shift d).unfold maps d = ds
  | .nil, _ => rfl
  | .cons _ _ ϰ ds, d => by
    simp only [ResumedNestCases.shift, ResumedNestCases.unfold, ϰ.shift_unfold d, ds.shift_unfold d]

theorem ResumedNestCtors.shift_unfold : (cs : ResumedNestCtors) → (d : Nat) →
    (cs.shift d).unfold maps d = cs
  | .nil, _ => rfl
  | .cons _ fs cs, d => by
    simp only [ResumedNestCtors.shift, ResumedNestCtors.unfold, fs.shift_unfold d,
      cs.shift_unfold d]

theorem ResumedNestFields.shift_unfold : (fs : ResumedNestFields) → (d : Nat) →
    (fs.shift d).unfold maps d = fs
  | .nil, _ => rfl
  | .cons _ ϰ fs, d => by
    simp only [ResumedNestFields.shift, ResumedNestFields.unfold, ϰ.shift_unfold d,
      fs.shift_unfold d]

end

mutual

/-- The unfolding of a map commutes with a shift below it, when the maps are closed. -/
theorem ResumedNest.unfold_shift_of_le (hm : ∀ j c, (maps j).ClosedAt c) {c d : Nat} (h : c ≤ d) :
    (ϰ : ResumedNest) → (ϰ.shift c).unfold maps (d + 1) = (ϰ.unfold maps d).shift c
  | .plain | .direct _ => rfl
  | .codata ds j =>
    congrArg (ResumedNest.codata · j) (ds.unfold_shift_of_le hm (Nat.succ_le_succ h))
  | .data cs j => congrArg (ResumedNest.data · j) (cs.unfold_shift_of_le hm (Nat.succ_le_succ h))
  | .self i j => by
    simp only [ResumedNest.shift, ResumedNest.unfold]
    by_cases hc : i < c
    · have hd : i < d := Nat.lt_of_lt_of_le hc h
      simp only [hc, hd, Nat.lt_succ_of_lt hd, ↓reduceIte, ResumedNest.shift]
    · by_cases hd : i < d
      · simp only [hc, hd, Nat.succ_lt_succ hd, ↓reduceIte, ResumedNest.shift]
      · have hd' : ¬i + 1 < d + 1 := fun h' => hd (Nat.lt_of_succ_lt_succ h')
        by_cases he : i = d
        · subst he
          simp only [hc, hd', ↓reduceIte, Nat.lt_irrefl]
          exact (hm j c).symm
        · have he' : ¬i + 1 = d + 1 := fun h' => he (Nat.succ.inj h')
          have hi : d < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hd) (Ne.symm he)
          have hi' : ¬i - 1 < c := fun h' => by omega
          simp only [hc, hd, hd', he, he', hi', ↓reduceIte, ResumedNest.shift, Nat.add_sub_cancel,
            Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le d) hi)]

theorem ResumedNestCases.unfold_shift_of_le (hm : ∀ j c, (maps j).ClosedAt c) {c d : Nat}
    (h : c ≤ d) :
    (ds : ResumedNestCases) → (ds.shift c).unfold maps (d + 1) = (ds.unfold maps d).shift c
  | .nil => rfl
  | .cons _ _ ϰ ds => by
    simp only [ResumedNestCases.shift, ResumedNestCases.unfold, ϰ.unfold_shift_of_le hm h,
      ds.unfold_shift_of_le hm h]

theorem ResumedNestCtors.unfold_shift_of_le (hm : ∀ j c, (maps j).ClosedAt c) {c d : Nat}
    (h : c ≤ d) :
    (cs : ResumedNestCtors) → (cs.shift c).unfold maps (d + 1) = (cs.unfold maps d).shift c
  | .nil => rfl
  | .cons _ fs cs => by
    simp only [ResumedNestCtors.shift, ResumedNestCtors.unfold, fs.unfold_shift_of_le hm h,
      cs.unfold_shift_of_le hm h]

theorem ResumedNestFields.unfold_shift_of_le (hm : ∀ j c, (maps j).ClosedAt c) {c d : Nat}
    (h : c ≤ d) :
    (fs : ResumedNestFields) → (fs.shift c).unfold maps (d + 1) = (fs.unfold maps d).shift c
  | .nil => rfl
  | .cons _ ϰ fs => by
    simp only [ResumedNestFields.shift, ResumedNestFields.unfold, ϰ.unfold_shift_of_le hm h,
      fs.unfold_shift_of_le hm h]

end

mutual

/-- The unfolding of a map commutes with a shift out of it, when the maps are closed. -/
theorem ResumedNest.shift_succ_unfold (hm : ∀ j c, (maps j).ClosedAt c) (d : Nat) :
    (ϰ : ResumedNest) → (ϰ.shift (d + 1)).unfold maps d = (ϰ.unfold maps d).shift d
  | .plain | .direct _ => rfl
  | .codata ds j => congrArg (ResumedNest.codata · j) (ds.shift_succ_unfold hm (d + 1))
  | .data cs j => congrArg (ResumedNest.data · j) (cs.shift_succ_unfold hm (d + 1))
  | .self i j => by
    simp only [ResumedNest.shift, ResumedNest.unfold]
    by_cases hd : i < d
    · simp only [hd, Nat.lt_succ_of_lt hd, ↓reduceIte, ResumedNest.shift]
    · by_cases he : i = d
      · subst he
        simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl]
        exact (hm j i).symm
      · have hi : d < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hd) (Ne.symm he)
        have h₁ : ¬i < d + 1 := fun h => absurd (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ h))
          (Nat.lt_irrefl d)
        have h₂ : ¬i + 1 < d := fun h => hd (Nat.lt_of_succ_lt h)
        have h₃ : ¬i + 1 = d := fun h => hd (h ▸ Nat.lt_succ_self i)
        have h₄ : ¬i - 1 < d := fun h' => by omega
        simp only [h₁, h₂, h₃, h₄, hd, he, ↓reduceIte, ResumedNest.shift, Nat.add_sub_cancel,
          Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le d) hi)]

theorem ResumedNestCases.shift_succ_unfold (hm : ∀ j c, (maps j).ClosedAt c) (d : Nat) :
    (ds : ResumedNestCases) → (ds.shift (d + 1)).unfold maps d = (ds.unfold maps d).shift d
  | .nil => rfl
  | .cons _ _ ϰ ds => by
    simp only [ResumedNestCases.shift, ResumedNestCases.unfold, ϰ.shift_succ_unfold hm d,
      ds.shift_succ_unfold hm d]

theorem ResumedNestCtors.shift_succ_unfold (hm : ∀ j c, (maps j).ClosedAt c) (d : Nat) :
    (cs : ResumedNestCtors) → (cs.shift (d + 1)).unfold maps d = (cs.unfold maps d).shift d
  | .nil => rfl
  | .cons _ fs cs => by
    simp only [ResumedNestCtors.shift, ResumedNestCtors.unfold, fs.shift_succ_unfold hm d,
      cs.shift_succ_unfold hm d]

theorem ResumedNestFields.shift_succ_unfold (hm : ∀ j c, (maps j).ClosedAt c) (d : Nat) :
    (fs : ResumedNestFields) → (fs.shift (d + 1)).unfold maps d = (fs.unfold maps d).shift d
  | .nil => rfl
  | .cons _ ϰ fs => by
    simp only [ResumedNestFields.shift, ResumedNestFields.unfold, ϰ.shift_succ_unfold hm d,
      fs.shift_succ_unfold hm d]

end

end Sic.Core
