module

public import Sic.Core.Evaluation.Uniqueness.Annotations
public import Sic.Core.Evaluation.Uniqueness.Need
import Sic.Core.Evaluation.Conservation.Binders
import Sic.Core.Evaluation.Conservation.Demands
import Sic.Core.Evaluation.Uniqueness.Binders
import Sic.Core.Evaluation.Uniqueness.Environments
import Sic.Core.Evaluation.Uniqueness.Positions

/-!
# Branches of the Recursors

This module states what the proof of the invariant of the uniqueness at run time reads of the run of
a branch of a recursor, whatever the value that the recursor eliminates, a constructor or `↯`: the
invariant of the recursor follows from those of the recursive results and of the branch.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The invariant of a recursor of the multiplicity `ρ`, whose branch has the fields `as`, of the
reaches `Us`, and the recursive results `rs`, given the invariants `hr` of these results and `hv` of
the branch.
The branch reads no reference to a field that the value eliminated, of the reach `U_a`, does not
make, `hread`, and nothing else refers to what a field that the branch owns alone claims,
`howned`. -/
theorem Heap.EnvReach.branch {Ω : Name → Multiplicity} {ϖ ρ θ o' : Multiplicity} {n a b : Nat}
    {H H₂ H' : Heap} {E as rs : List Nat} {φ χ δ : MultiplicityVector n}
    {πs κs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity} {ks : Fin b → RecursiveResult}
    {v : Nat} {g : Heap.Annotation} {U_χ U_a F : Demand} {Us : List Demand}
    (hE : Heap.EnvReach H g E χ U_χ)
    (hχ : χ ≤ᶜ δ +ᶜ (Multiplicity.computed (List.ofFn ks) (List.ofFn πs') ·ᶜ χ))
    (hUs : List.Pointwise (Heap.ValueReach H g) as Us) (has : as.length = a) (hrs : rs.length = b)
    (hk : ∀ (j : Nat) (k : RecursiveResult) (π : Multiplicity), (List.ofFn ks)[j]? = some k →
      k ≠ .erased → (List.ofFn πs')[j]? = some π → π ≠ .zero)
    (hF : ∀ c, H.length ≤ c → F c = .zero)
    (hc : ∀ c, Heap.EnvClaims H g E φ χ c → F c + (ρ.references * U_a c + U_χ c) ≠ .omega)
    (hread : ∀ c, ρ.references * U_a c = .zero →
      Demand.positions (List.ofFn πs) Us c = .zero ∧
        ∀ (j : Nat) (k : RecursiveResult) (l : Nat), (List.ofFn ks)[j]? = some k →
          k.fieldPosition = some l → k.factor ≠ .zero → ρ.references * Us.getD l 𝟘ᵛ c = .zero)
    (howned : ∀ l : Fin a, θ * κs l = .one → πs l ≠ .zero → πs l = .one ∧
      ∀ (ℓ c : Nat), as[(l : Nat)]? = some ℓ → Heap.Claims H g ℓ c →
        F c = .zero ∧ U_χ c = .zero ∧ Demand.positions (List.ofFn πs) Us c = .one ∧
          Demand.need ρ Us U_χ (List.ofFn ks) c = .zero)
    (hH₂ : H.Extends H₂)
    (hr : ∀ {U_δ : Demand}, (∀ c, U_χ c = .zero → U_δ c = .zero) →
      (∀ c, H.length ≤ c →
        (F +ᶜ (U_δ +ᶜ Demand.positions (List.ofFn πs) Us)) c = .zero) →
      (∀ (j : Nat) (k : RecursiveResult), (List.ofFn ks)[j]? = some k → k.factor ≠ .zero →
        ∀ c, Heap.EnvClaims H g E φ χ c → (F +ᶜ (U_δ +ᶜ Demand.positions (List.ofFn πs) Us)) c +
          Demand.need ρ Us U_χ (List.ofFn ks) c ≠ .omega) →
      ∃ g₂ Vs, Heap.Annotation.Extends H g g₂ ∧ g₂.Invariant Ω H₂ ∧
        List.Pointwise (Heap.ValueReach H₂ g₂) rs Vs ∧
        (∀ c, c < H.length → Demand.need ρ Us U_χ (List.ofFn ks) c = .zero →
          ∀ V ∈ Vs, V c = .zero) ∧
        (∀ (c j r : Nat), rs[j]? = some r → (List.ofFn πs')[j]? = some Multiplicity.one →
          (∀ k, (List.ofFn ks)[j]? = some k → k ≠ .erased → k.ownership o' = .one) →
            Heap.Claims H₂ g₂ r c → (F +ᶜ (U_δ +ᶜ Demand.positions (List.ofFn πs) Us)) c +
              Demand.positions (List.ofFn πs') Vs c ≠ .omega))
    (hv : ∀ {g₂ : Heap.Annotation} {U_E : Demand}, g₂.Invariant Ω H₂ →
      Heap.EnvReach (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) g₂
        ((List.range' H₂.length (as ++ rs).length).reverse ++ E) (δ.extendBinders πs πs') U_E →
      (∀ c, (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)).length ≤ c →
        F c = .zero) →
      (∀ c, Heap.EnvClaims (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) g₂
        ((List.range' H₂.length (as ++ rs).length).reverse ++ E)
        (φ.extendBinders (fun l => θ * κs l) (fun j => (ks j).ownership o' * πs' j))
        (δ.extendBinders πs πs') c → F c + U_E c ≠ .omega) →
      ∃ g' U, Heap.Annotation.Extends
          (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) g₂ g' ∧
        g'.Invariant Ω H' ∧ Heap.ValueReach H' g' v U ∧
        (∀ c, c < (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)).length →
          U_E c = .zero → U c = .zero) ∧
        (o' = .one → ∀ c, Heap.Claims H' g' v c → F c + U c ≠ .omega)) :
    ∃ g' U, Heap.Annotation.Extends H g g' ∧ g'.Invariant Ω H' ∧ Heap.ValueReach H' g' v U ∧
      (∀ c, c < H.length → ρ.references * U_a c + U_χ c = .zero → U c = .zero) ∧
      (o' = .one → ∀ c, Heap.Claims H' g' v c → F c + U c ≠ .omega) := by
  obtain ⟨U', hU', hE'⟩ := hE.toEnvSum.le hχ
  obtain ⟨U_δ, Uχs, rfl, hEδ, hEs⟩ := hE'.split
  obtain ⟨Uχ', rfl, hEχ'⟩ := hEs.unsmul
  obtain rfl := hE.det hEχ'.toEnvReach
  have hχpt : ∀ c, U_χ c ≤ U_δ c +
      Multiplicity.computed (List.ofFn ks) (List.ofFn πs') * U_χ c := hU'
  have hδ0 : ∀ c, U_χ c = .zero → U_δ c = .zero := fun c => (by decide : ∀ c d s : Multiplicity,
    c ≤ d + s * c → c = .zero → d = .zero) _ _ _ (hχpt c)
  have hlen : (List.ofFn ks).length = (List.ofFn πs').length := by simp
  have hUs0 : ∀ c, H.length ≤ c → Demand.positions (List.ofFn πs) Us c = .zero := fun c hc =>
    Demand.positions_eq_zero _ _ (Heap.ValueReach.pointwise_eq_zero hUs hc)
  have scope_claimed : ∀ c, Heap.EnvClaims H g E φ χ c →
      U_χ c ≠ .zero ∧ ρ.references * U_a c = .zero ∧ F c + U_χ c ≠ .omega := fun c hcl => by
    have hχc := hcl.reach_ne_zero hE
    obtain ⟨h0, h⟩ := (by decide : ∀ f x c : Multiplicity, f + (x + c) ≠ .omega → c ≠ .zero →
      x = .zero ∧ f + c ≠ .omega) _ _ _ (hc c hcl) hχc
    exact ⟨hχc, h0, h⟩
  obtain ⟨g₂, Vs, hg₁₂, hg₂, hVs, hA_R, hB_R⟩ := hr hδ0
    (fun c hc => by
      show F c + (U_δ c + Demand.positions (List.ofFn πs) Us c) = _
      rw [hF c hc, hEδ.toEnvReach.eq_zero c hc, hUs0 c hc]
      rfl)
    (fun j k hj hf c hcl => by
      obtain ⟨hχc, hra, hfc⟩ := scope_claimed c hcl
      obtain ⟨hP0, hrec⟩ := hread c hra
      show (F c + (U_δ c + Demand.positions (List.ofFn πs) Us c)) + _ ≠ _
      rw [hP0]
      exact (by decide : ∀ f c d s n : Multiplicity, f + c ≠ .omega → c ≠ .zero →
        c ≤ d + s * c → s ≠ .zero → s * c ≤ n → (f + (d + .zero)) + n ≠ .omega)
        _ _ _ _ _ hfc hχc (hχpt c) (Demand.computed_ne_zero hlen hj hf hk)
        (Demand.computed_mul_le_need hlen hrec hk))
  have hH : H₂.Extends (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) :=
    List.prefix_append _ _
  have hgr := Heap.Annotation.Extends.refl H₂ g₂
  obtain ⟨C, hEN, -, hC0, hCc⟩ := Heap.EnvSum.bindBranch ϖ πs πs'
    (hEδ.toEnvReach.mono (hH₂.trans hH) hg₁₂).toEnvSum
    (hUs.imp fun _ _ h => h.mono (hH₂.trans hH) hg₁₂) (hVs.imp fun _ _ h => h.mono hH hgr) has hrs
  have hcell : ∀ (j : Nat) (π : Multiplicity) (ℓ : Nat),
      (List.ofFn πs ++ List.ofFn πs')[j]? = some π → (as ++ rs)[j]? = some ℓ →
      (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs))[H₂.length + j]? =
        some (.cell (ϖ * π) ℓ) := fun j π ℓ h₁ h₂ =>
    Heap.bind_getElem? H₂ _ _ j _ _ (by rw [List.getElem?_map, h₁]; rfl) h₂
  have new_cell_referred_once : ∀ (j : Nat),
      (List.ofFn πs ++ List.ofFn πs')[j]? = some Multiplicity.one →
      F (H₂.length + j) + (U_δ (H₂.length + j) + C (H₂.length + j) +
        (Demand.positions (List.ofFn πs) Us (H₂.length + j) +
          Demand.positions (List.ofFn πs') Vs (H₂.length + j))) ≠ .omega := fun j hj => by
    have hle : H.length ≤ H₂.length + j := Nat.le_trans hH₂.length_le (Nat.le_add_right _ _)
    rw [hF _ hle, hEδ.toEnvReach.eq_zero _ hle, hCc j _ hj, hUs0 _ hle,
      Demand.positions_eq_zero _ _
        (Heap.ValueReach.pointwise_eq_zero hVs (Nat.le_add_right _ _))]
    decide
  obtain ⟨g₃, U, hg₂₃, hg₃, hU, hA_N, hB_N⟩ := hv hg₂ hEN.toEnvReach
    (fun c hc => hF c (Nat.le_trans (hH₂.trans hH).length_le hc))
    (fun c hcl => by
      show F c + (U_δ c + C c + (Demand.positions (List.ofFn πs) Us c +
        Demand.positions (List.ofFn πs') Vs c)) ≠ _
      rw [show (as ++ rs).length = a + b by simp [has, hrs]] at hcl
      rcases Heap.EnvClaims.bind_cases hcl with ⟨l, hφl, hπl, hcl⟩ | ⟨j, hφj, hπj, hcl⟩ | hsc
      · -- The variable of a field that the branch owns alone.
        obtain ⟨hπ1, hfield⟩ := howned l hφl hπl
        have hal : as[(l : Nat)]? = some as[(l : Nat)] := List.getElem?_eq_getElem (has ▸ l.2)
        have hπsl : (List.ofFn πs ++ List.ofFn πs')[(l : Nat)]? = some Multiplicity.one := by
          rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]
          simp [hπ1]
        rcases hcl.cell_inv (hcell l _ _ hπsl (by
          rw [List.getElem?_append_left (has ▸ l.2)]; exact hal)) with rfl | hcl'
        · exact new_cell_referred_once l hπsl
        · obtain ⟨U_l, -, hUal⟩ := hUs.getElem? hal
          have hclH := hcl'.of_extends (hH₂.trans hH) hg₁₂ (.inl ⟨_, hUal⟩)
          obtain ⟨hf0, hχ0, hp1, hn0⟩ := hfield _ c hal hclH
          have hlt := hUal.lt (hclH.reach_ne_zero.1 _ hUal)
          rw [hf0, hδ0 c hχ0, hC0 c (Nat.lt_of_lt_of_le hlt hH₂.length_le), hp1,
            Demand.positions_eq_zero _ _ (hA_R c hlt hn0)]
          decide
      · -- The variable of a recursive result that the branch owns alone.
        obtain ⟨hw1, hπ1⟩ := Multiplicity.mul_eq_one _ _ hφj
        obtain ⟨r_j, hrj⟩ : ∃ r_j, rs[(j : Nat)]? = some r_j :=
          ⟨_, List.getElem?_eq_getElem (hrs ▸ j.2)⟩
        have hπsj : (List.ofFn πs ++ List.ofFn πs')[a + (j : Nat)]? = some Multiplicity.one := by
          rw [List.getElem?_append_right (by simp), List.getElem?_ofFn]
          simp [hπ1]
        rcases hcl.cell_inv (hcell (a + j) _ r_j hπsj (by
          rw [List.getElem?_append_right (by omega), has, Nat.add_sub_cancel_left]
          exact hrj)) with rfl | hcl'
        · exact new_cell_referred_once (a + j) hπsj
        · obtain ⟨V_j, -, hVj⟩ := hVs.getElem? hrj
          have hcl₂ := hcl'.of_extends hH hgr (.inl ⟨_, hVj⟩)
          have h : (F c + (U_δ c + Demand.positions (List.ofFn πs) Us c)) +
              Demand.positions (List.ofFn πs') Vs c ≠ .omega :=
            hB_R c j _ hrj (by rw [List.getElem?_ofFn]; simp [hπ1])
              (fun k hk _ => by
                obtain rfl : ks j = k := by simpa [List.getElem?_ofFn] using hk
                exact hw1) hcl₂
          rw [hC0 c (hVj.lt (hcl₂.reach_ne_zero.1 _ hVj))]
          exact (by decide : ∀ f d p v : Multiplicity, (f + (d + p)) + v ≠ .omega →
            f + (d + .zero + (p + v)) ≠ .omega) _ _ _ _ h
      · -- A variable of the scope that the branch owns alone and reads.
        have hsc₀ := hsc.of_extends (hH₂.trans hH) hg₁₂ hEδ.toEnvReach
        have hδc : U_δ c ≠ .zero := hsc₀.reach_ne_zero hEδ.toEnvReach
        obtain ⟨hχc, hra, hfc⟩ := scope_claimed c (hsc₀.imp fun x hx =>
          (by decide : ∀ c d s : Multiplicity, c ≤ d + s * c → d ≠ .zero → c ≠ .zero)
            _ _ _ (hχ x) hx)
        have hs0 := (by decide : ∀ f c d s : Multiplicity, f + c ≠ .omega → c ≠ .zero →
          d ≠ .zero → c ≤ d + s * c → s = .zero) _ _ _ _ hfc hχc hδc (hχpt c)
        have hlt := hE.lt hχc
        rw [(hread c hra).1, hC0 c (Nat.lt_of_lt_of_le hlt hH₂.length_le),
          Demand.positions_eq_zero _ _
            (hA_R c hlt (Demand.need_eq_zero_of_computed hlen hs0 hk))]
        exact (by decide : ∀ f c d s : Multiplicity, f + c ≠ .omega → c ≠ .zero →
          d ≠ .zero → c ≤ d + s * c → f + (d + .zero + (.zero + .zero)) ≠ .omega)
          _ _ _ _ hfc hχc hδc (hχpt c))
  refine ⟨g₃, U, hg₁₂.trans (hH₂.trans hH) hg₂₃, hg₃, hU, fun c hlt h0 => ?_, hB_N⟩
  obtain ⟨hP0, hrec⟩ := hread c (Multiplicity.add_eq_zero_left _ _ h0)
  have hχ0 := Multiplicity.add_eq_zero_right _ _ h0
  refine hA_N c (Nat.lt_of_lt_of_le hlt (hH₂.trans hH).length_le) ?_
  show U_δ c + C c + (Demand.positions (List.ofFn πs) Us c +
    Demand.positions (List.ofFn πs') Vs c) = _
  rw [hδ0 c hχ0, hC0 c (Nat.lt_of_lt_of_le hlt hH₂.length_le), hP0,
    Demand.positions_eq_zero _ _ (hA_R c hlt (Demand.need_eq_zero hrec hχ0))]
  rfl

end Sic.Core
