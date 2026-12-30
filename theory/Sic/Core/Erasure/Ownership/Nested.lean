module

public import Sic.Core.Erasure.Nested
public import Sic.Core.Erasure.Ownership
import Sic.Core.Erasure.Ownership.Renaming
import Sic.Core.Erasure.Usage.Renaming

/-!
# Ownership of the Corecursors of the Nested Results

This module states that the corecursor that the evaluation builds for a nested result, in
`Sic/Core/Erasure/Nested.lean`, has the ownership `1` of a new value, when the branches of the
recursor have their ownerships, the shape has the ownerships `ς` and `χ` of the branches and meets
the requirements of the recursions, and the variable of the field, seen at `ς`, keeps the ownership
`o` of the term of each level of the recursion.
Each built branch sees the scope at `ς · φ`, observes the path from the field, whose ownership keeps
`o` at each step, as the shape requires, and gives the recursor on the observation, whose branches
are checked a second time at `ς · φ` with the ownership `χ` of the result of the lifted destructor,
or the corecursor of the next lifting, a new value, whose branches see the scope at
`ς · ς · φ = ς · φ`.
When `o` is not `0`, it is within the ownership that the destructor states, which the observation
has, and when `o` is `0`, the observation has the ownership `0` of the value that it observes.
At the multiplicity `0`, the recursor runs on the term of the skeleton of the motive, of the
ownership `1`, lowered to some `o₀ ≤ 1` whose branches are checked at `o₀ · ϱ = o`, as the term of a
recursor on an erased term: a requirement `ϱ = 0` gives `o = 0`, which no `o₀ ≤ 1` keeps by itself.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

namespace MultiplicityVector

theorem extendBinders_argVar {m c : Nat} (φ : MultiplicityVector m) (πs : Fin 0 → Multiplicity)
    (πs' : Fin c → Multiplicity) (k : Fin c) :
    φ.extendBinders πs πs' (Shape.argVar m c k) = πs' k := by
  have hv : (Shape.argVar m c k : Nat) = c - 1 - k := rfl
  have hk : (Shape.argVar m c k : Nat) < c := by rw [hv]; omega
  simp only [MultiplicityVector.extendBinders, hk, ↓reduceDIte]
  exact congrArg πs' (Fin.ext (show c - 1 - (Shape.argVar m c k : Nat) = k by rw [hv]; omega))

end MultiplicityVector

theorem Shape.Next.scale_mul (ς : Multiplicity) : (next : Shape.Next) → next.scale ς * ς = ς
  | .recursor _ => by cases ς <;> rfl
  | .lifting _ _ => Multiplicity.mul_idem ς
  | .self => by cases ς <;> rfl

theorem Targets.Ownership.ofVars {Ω : Name → Multiplicity} {n : Nat} {φ : MultiplicityVector n} :
    {c : Nat} → (πs ϱs ws : Fin c → Multiplicity) → (xs : Fin c → Fin n) →
      (∀ k, πs k ≠ .zero → φ (xs k) = ws k) → (∀ k, ϱs k ≤ ws k) →
        Targets.Ownership Ω φ (List.ofFn ws) (Targets.ofVars πs ϱs xs)
  | 0, _, _, _, _, _, _ => .nil
  | _ + 1, πs, ϱs, ws, xs, hx, hϱ => by
    have hs := Targets.Ownership.ofVars (Ω := Ω) (fun k => πs k.succ) (fun k => ϱs k.succ)
      (fun k => ws k.succ) (fun k => xs k.succ) (fun k h => hx k.succ h) (fun k => hϱ k.succ)
    have hM : Target.Ownership Ω φ (ws 0) (if πs 0 = .zero then .erased else .var (xs 0)) := by
      split
      · exact .erased _
      · rename_i h
        rw [← hx 0 h]
        exact .var _
    rw [List.ofFn_succ]
    exact .cons hM (hϱ 0) hs

theorem TargetBranches.Ownership.second {Ω : Name → Multiplicity} {n : Nat}
    {φ : MultiplicityVector n} {ρ o o' ς χ : Multiplicity} :
    {Ns : TargetBranches n} → TargetBranches.Ownership Ω φ ρ o o' ς χ Ns →
      TargetBranches.Ownership Ω (ς ·ᶜ φ) ρ o χ ς χ Ns
  | _, .nil => .nil
  | _, .cons _ hN' hks hNs => by
    have h : ς ·ᶜ (ς ·ᶜ φ) = ς ·ᶜ φ :=
      funext fun x => (by decide : ∀ a b : Multiplicity, a * (a * b) = a * b) ς (φ x)
    refine .cons hN' ?_ hks hNs.second
    rw [h]
    exact hN'

mutual

theorem TargetCorecBranches.Ownership.branches {top : Bool} {Ω : Name → Multiplicity}
    {ρ ϱ o ς χ : Multiplicity} (hϱ : o * ϱ = o) (hz : ρ = .zero → ∃ o₀, o₀ ≤ .one ∧ o₀ * ϱ = o) :
    {m : Nat} → {φ : MultiplicityVector m} → {M : Target m} → {Ns : TargetBranches m} →
      (σ : Shape) → (ρ * σ.factor ≠ .zero → Target.Ownership Ω (ς ·ᶜ φ) o M) →
        TargetBranches.Ownership Ω (ς ·ᶜ φ) ρ o χ ς χ Ns → σ.Uniform ς χ →
          (ρ * σ.factor ≠ .zero → σ.Requires o ς) →
            TargetCorecBranches.Ownership Ω φ (σ.branches top ρ ϱ M Ns)
  | _, _, _, _, .nil, _, _, _, _ => .nil
  | m, φ, M, Ns, .cons i c ρᵢ πs ϱs πs' ϱs' ψ ς' ψ₀ ς₀ next rest, hM, hNs, hσ, hR => by
    have hg₁ : ρ * (ρᵢ * next.factor) ≠ .zero →
        ρ * (Shape.cons i c ρᵢ πs ϱs πs' ϱs' ψ ς' ψ₀ ς₀ next rest).factor ≠ .zero :=
      fun hn h0 => hn (Shape.mul_factor_cons_eq_zero h0).1
    have hg₂ : ρ * rest.factor ≠ .zero →
        ρ * (Shape.cons i c ρᵢ πs ϱs πs' ϱs' ψ ς' ψ₀ ς₀ next rest).factor ≠ .zero :=
      fun hn h0 => hn (Shape.mul_factor_cons_eq_zero h0).2
    have runs_through_result : ρᵢ ≠ .zero → ρ * next.factor ≠ .zero →
        ρ * (Shape.cons i c ρᵢ πs ϱs πs' ϱs' ψ ς' ψ₀ ς₀ next rest).factor ≠ .zero :=
      fun hρᵢ hn => hg₁ fun h0 => hn (Multiplicity.mul_mul_eq_zero _ _ _ hρᵢ h0)
    obtain ⟨hς', rfl, hnext, hrest⟩ := hσ
    subst ς'
    refine .cons (fun os v hos hv => ?_) (by
        cases top
        · nofun
        · cases next with
          | recursor _ | self => nofun
          | lifting top _ => cases top <;> nofun)
      (TargetCorecBranches.Ownership.branches hϱ hz rest (fun hn => hM (hg₂ hn)) hNs hrest
        fun hn => ⟨(hR (hg₂ hn)).1.2, (hR (hg₂ hn)).2.2⟩)
    have hv' : v = next.ownership χ := by
      rcases hv with ⟨_, hv⟩ | ⟨h, rfl⟩
      · rw [ResultOwnership.value_const] at hv
        exact (Option.some.inj hv).symm
      · cases next with
        | self | lifting _ _ => rfl
        | recursor _ => cases top <;> exact absurd rfl h
    subst hv'
    show Target.Ownership Ω _ _ (if ρᵢ = .zero then .erased else _)
    by_cases hρᵢ : ρᵢ = .zero
    · simp only [hρᵢ, ↓reduceIte]
      exact .erased _
    · simp only [hρᵢ, ↓reduceIte]
      have hg := runs_through_result hρᵢ
      have branch_owned : ∀ φb : MultiplicityVector (m + (0 + c)),
          (∀ x, φb (x.addNat (0 + c)) = ς * φ x) →
          (∀ k, φb (Shape.argVar m c k) = os k * πs' k) →
          Target.Ownership Ω φb (next.ownership χ)
            (next.body ρ ϱ
              (.obs (M.rename (TargetRen.shift m (0 + c))) i ψ₀ ς₀
                (Targets.ofVars πs ϱs (Shape.argVar m c)))
              (Ns.rename (TargetRen.shift m (0 + c)))) := by
        intro φb hsh harg
        have hsh' : ∀ x y, TargetRen.shift m (0 + c) x = some y →
            (next.scale ς ·ᶜ φb) y = (ς ·ᶜ φ) x :=
          fun x y h => by
            obtain rfl := Option.some.inj h
            show next.scale ς * φb _ = ς * φ x
            rw [hsh x, (by decide : ∀ a b f : Multiplicity, a * (b * f) = (a * b) * f),
              next.scale_mul ς]
        refine Target.Ownership.body hϱ hz next (fun hn => ?_) (hNs.rename _ hsh') hnext
          (fun hn => ⟨((hR (hg hn)).1.1 hρᵢ).2.2, ((hR (hg hn)).2.1 hρᵢ).2⟩)
        obtain ⟨hς₀, hargs, -⟩ := (hR (hg hn)).1.1 hρᵢ
        obtain ⟨hϱs, v₀, hv₀⟩ := hargs os hos
        have hov := ((hR (hg hn)).2.1 hρᵢ).1 os hos v₀ hv₀
        have hargs' : Targets.Ownership Ω (next.scale ς ·ᶜ φb) _
            (Targets.ofVars πs ϱs (Shape.argVar m c)) :=
          Targets.Ownership.ofVars πs ϱs (Shape.argOwnerships (next.scale ς) os πs ϱs πs') _
            (fun k hk => by
              show next.scale ς * φb _ = _
              rw [harg k]
              simp only [Shape.argOwnerships, hk, ↓reduceIte])
            hϱs
        by_cases ho0 : o = .zero
        · subst ho0
          exact .obsZero ((hM (hg hn)).rename _ hsh') hargs' hv₀ hς₀
        · exact .sub (.obs ((hM (hg hn)).rename _ hsh') hargs' hv₀ hς₀)
            ((by decide : ∀ o v : Multiplicity, o ≠ .zero → o ≤ o * v → o ≤ v) _ _ ho0 hov)
      exact branch_owned _ (fun x => MultiplicityVector.extendBinders_addNat _ _ _ x)
        (fun k => MultiplicityVector.extendBinders_argVar _ _ _ k)

theorem Target.Ownership.body {Ω : Name → Multiplicity} {ρ ϱ o ς χ : Multiplicity}
    (hϱ : o * ϱ = o) (hz : ρ = .zero → ∃ o₀, o₀ ≤ .one ∧ o₀ * ϱ = o) {m : Nat}
    {φ : MultiplicityVector m}
    {O : Target m} {Ns : TargetBranches m} :
    (next : Shape.Next) → (ρ * next.factor ≠ .zero → Target.Ownership Ω (next.scale ς ·ᶜ φ) o O) →
      TargetBranches.Ownership Ω (next.scale ς ·ᶜ φ) ρ o χ ς χ Ns → next.Uniform ς χ →
        (ρ * next.factor ≠ .zero → next.Requires o ς) →
          Target.Ownership Ω φ (next.ownership χ) (next.body ρ ϱ O Ns)
  | .recursor K, hO, hNs, _, _ => by
    have h1 : (Shape.Next.scale ς (.recursor K) ·ᶜ φ) = φ :=
      (MultiplicityVector.module Multiplicity.modality).one_smul φ
    rw [h1] at hO hNs
    show Target.Ownership Ω φ χ (.recursor ρ ϱ (if ρ = .zero then K.target else O) Ns)
    split
    · rename_i h
      obtain ⟨o₀, ho₀, rfl⟩ := hz h
      exact .recursor (.sub K.ownership ho₀) hNs
    · rename_i h
      exact .recursor (hO fun h0 => h ((Multiplicity.modality.semiring.mul_one ρ).symm.trans h0))
        (by rw [hϱ]; exact hNs)
  | .lifting _ σ, hO, hNs, hσ, hreq =>
    .corec (os := []) .nil (TargetCorecBranches.Ownership.branches hϱ hz σ hO hNs hσ hreq)
  | .self, hO, _, _, _ => by
    have h1 : (Shape.Next.scale ς .self ·ᶜ φ) = φ :=
      (MultiplicityVector.module Multiplicity.modality).one_smul φ
    rw [h1] at hO
    show Target.Ownership Ω φ .one
      (.ctor 0 (.cons .omega .omega (if ρ = .zero then .erased else O) .nil))
    refine .ctor (.cons (o := o) ?_ ((by decide : ∀ a : Multiplicity, .omega ≤ a) o) .nil)
    split
    · exact .erased _
    · rename_i h
      exact hO fun h0 => h ((by decide : ∀ r : Multiplicity, r * .omega = .zero → r = .zero) _ h0)

end

theorem Target.Ownership.nested {Ω : Name → Multiplicity} {ρ ϱ o o' ς χ : Multiplicity}
    (hϱ : o * ϱ = o) (hz : ρ = .zero → ∃ o₀, o₀ ≤ .one ∧ o₀ * ϱ = o) {n : Nat}
    {φ : MultiplicityVector n}
    {φ' : MultiplicityVector (n + 1)} (hφ : ∀ x, φ' (x.addNat 1) = φ x)
    {σ : Shape} (hf : ρ * σ.factor ≠ .zero → o ≤ ς * φ' 0) {Ns : TargetBranches n}
    (hNs : TargetBranches.Ownership Ω φ ρ o o' ς χ Ns) (hσ : σ.Uniform ς χ)
    (hreq : ρ * σ.factor ≠ .zero → σ.Requires o ς) :
    Target.Ownership Ω φ' .one (Target.nested ρ ϱ σ Ns) := by
  have hNs' := hNs.second.rename (TargetRen.shift n 1) (φ' := ς ·ᶜ φ') fun x y h => by
    obtain rfl := Option.some.inj h
    show ς * φ' _ = ς * φ x
    rw [hφ x]
  exact .corec (os := []) .nil
    (TargetCorecBranches.Ownership.branches hϱ hz σ (fun h => .sub (.var 0) (hf h)) hNs' hσ hreq)

end Sic.Core
