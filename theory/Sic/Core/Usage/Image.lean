module

public import Sic.Core.Usage

/-!
# Image of the Mode

This module proves `(image_▶)` of annex 17 of RFC 36: the vector of a term checked in a mode lies in
the image of the mode, `γ ≤ ⌜m⌝ · γ`, and so do the vectors of the arguments of a telescope, of the
arguments of an instance and of the types of a telescope.
The proof is by mutual structural recursion on the derivations, in the clause `where` of the
theorem: each rule keeps its vector in the image of its mode, from the vectors of its premises, and
the recursor and the corecursor by their premise on the bound of the uses of their branches.

ADE prove it for their mode `𝟘ᵐ`, whose image is the vectors below `𝟘ᶜ`, as [`▸-𝟘ᵐ`][ADE]; their
mode `𝟙ᵐ`, as the mode `11ᵐ` here, has every vector in its image.
-/

@[expose] public section

namespace Sic.Grading.GradeVector

open Sic.Core

/-! ## Vectors in the Image of a Mode

The vectors in the image of a mode are closed under the operations that the rules apply to the
vectors of their premises, each law holding at every index by computation. -/

theorem image_zero {n : Nat} (m : Mode) : (𝟘ᶜ : GradeVector n) ≤ᶜ m.grade ·ᶜ 𝟘ᶜ :=
  fun _ => (by decide : ∀ m : Mode, Grade.zero ≤ m.grade * Grade.zero) m

theorem image_add {n : Nat} {m : Mode} {γ δ : GradeVector n} (hγ : γ ≤ᶜ m.grade ·ᶜ γ)
    (hδ : δ ≤ᶜ m.grade ·ᶜ δ) : γ +ᶜ δ ≤ᶜ m.grade ·ᶜ (γ +ᶜ δ) :=
  fun i => (by decide : ∀ (m : Mode) (a b : Grade), a ≤ m.grade * a → b ≤ m.grade * b →
    a + b ≤ m.grade * (a + b)) m _ _ (hγ i) (hδ i)

/-- A vector in the image of the mode `m ⊙ p`, counted `p` times, is in the image of `m`. -/
theorem image_smul_odot {n : Nat} {m : Mode} {p : Grade} {γ : GradeVector n}
    (hγ : γ ≤ᶜ (m ⊙ p).grade ·ᶜ γ) : p ·ᶜ γ ≤ᶜ m.grade ·ᶜ (p ·ᶜ γ) :=
  fun i => (by decide : ∀ (m : Mode) (p a : Grade), a ≤ (m ⊙ p).grade * a →
    p * a ≤ m.grade * (p * a)) m p _ (hγ i)

theorem image_update {n : Nat} (m : Mode) (i : Fin n) :
    update 𝟘ᶜ i m.grade ≤ᶜ m.grade ·ᶜ update 𝟘ᶜ i m.grade := fun j => by
  show (if j = i then m.grade else Grade.zero) ≤ m.grade * (if j = i then m.grade else Grade.zero)
  split
  · exact (by decide : ∀ m : Mode, m.grade ≤ m.grade * m.grade) m
  · exact (by decide : ∀ m : Mode, Grade.zero ≤ m.grade * Grade.zero) m

/-- A vector below a vector in the image of a mode is in the image of the mode. -/
theorem image_of_le {n : Nat} {m : Mode} {γ δ : GradeVector n} (hle : δ ≤ᶜ γ)
    (hγ : γ ≤ᶜ m.grade ·ᶜ γ) : δ ≤ᶜ m.grade ·ᶜ δ :=
  fun i => (by decide : ∀ (m : Mode) (a b : Grade), a ≤ b → b ≤ m.grade * b → a ≤ m.grade * a)
    m _ _ (hle i) (hγ i)

theorem image_of_extend {n : Nat} {c : Grade} {γ : GradeVector n} {q : Grade}
    (h : γ ∙ q ≤ᶜ c ·ᶜ (γ ∙ q)) : γ ≤ᶜ c ·ᶜ γ :=
  fun i => h i.succ

theorem image_of_extendParams {Γ : Scope} {c r : Grade} :
    {γ : GradeVector Γ.length} → (ps : List Parameter) →
      γ.extendParams r ps ≤ᶜ c ·ᶜ γ.extendParams r ps → γ ≤ᶜ c ·ᶜ γ
  | _, [], h => h
  | _, _ :: ps, h => image_of_extend (image_of_extendParams (Γ := .var :: Γ) ps h)

end Sic.Grading.GradeVector

namespace Sic.Core

open Sic.Grading

/-! ## Image of the Usage

The image of the mode of each judgment of usage is a field of `UsageInImage`. -/

/-- The vectors of the judgments of usage lie in the image of their mode.

ADE: [`▸-𝟘ᵐ`][ADE], in `Graded/Usage/Properties.agda`. -/
structure UsageInImage : Prop where
  /-- The vector of a term lies in the image of its mode.
  RFC: `\mathsf{image}_{▶}.t` -/
  usage : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
    {t : Term k Γ}, Usage sig γ m t → γ ≤ᶜ m.grade ·ᶜ γ
  /-- The vector of the arguments of a telescope lies in the image of their mode.
  RFC: `\mathsf{image}_{▶}.\bar t` -/
  usageArgs : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps},
    UsageArgs sig γ m ts → γ ≤ᶜ m.grade ·ᶜ γ
  /-- The vector of the arguments of an instance lies in the image of their mode.
  RFC: `\mathsf{image}_{▶}.\bar a` -/
  usageInstanceArgs : ∀ {sig : Signature} {k : Nat} {Γ Δ : Scope} {γ : GradeVector Γ.length}
    {m : Mode} {ζ : GradeVector Δ.length} {as : InstanceArgs k Γ Δ},
    UsageInstanceArgs sig γ m ζ as → γ ≤ᶜ m.grade ·ᶜ γ
  /-- The vector of the types of a telescope lies in the image of their mode.
  RFC: `\mathsf{image}_{▶}.\Theta` -/
  usageTelescope : ∀ {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps},
    UsageTelescope sig γ m Θ → γ ≤ᶜ m.grade ·ᶜ γ

/-- The vectors of the judgments of usage lie in the image of their mode.
RFC: `\mathsf{image}_{▶}.t`
RFC: `\mathsf{image}_{▶}.\bar t`
RFC: `\mathsf{image}_{▶}.\bar a`
RFC: `\mathsf{image}_{▶}.\Theta`

ADE: [`▸-𝟘ᵐ`][ADE], in `Graded/Usage/Properties.agda`. -/
theorem usageInImage : UsageInImage :=
  ⟨usage, usageArgs, usageInstanceArgs, usageTelescope⟩
where
  usage {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length} {m : Mode}
      {t : Term k Γ} : Usage sig γ m t → γ ≤ᶜ m.grade ·ᶜ γ
    | .var (m := m) (x := x) hts =>
      GradeVector.image_add (GradeVector.image_update m x.toFin) (usageArgs hts)
    | .const (m₁ := m) .. => GradeVector.image_zero m
    | .sort (m := m) => GradeVector.image_zero m
    | .inst (m := m) .. => GradeVector.image_zero m
    | .ctor _ _ _ hts => usageArgs hts
    | .recursor (ht := ht) (hδm := hδm) .. =>
      GradeVector.image_add (GradeVector.image_smul_odot (usage ht)) hδm
    | .obs _ _ _ ht hbs _ => GradeVector.image_add (usage ht) (usageArgs hbs)
    | .corec (hss := hss) (hδm := hδm) .. =>
      GradeVector.image_add (GradeVector.image_smul_odot (usageArgs hss)) hδm
    | .sub h hle => GradeVector.image_of_le hle (usage h)
  usageArgs {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {ts : Args k Γ ps} :
      UsageArgs sig γ m ts → γ ≤ᶜ m.grade ·ᶜ γ
    | .nil (m := m) => GradeVector.image_zero m
    | .cons ht hts => GradeVector.image_add (GradeVector.image_smul_odot (usage ht)) (usageArgs hts)
  usageInstanceArgs {sig : Signature} {k : Nat} {Γ : Scope} {γ : GradeVector Γ.length}
      {m : Mode} : {Δ : Scope} → {ζ : GradeVector Δ.length} → {as : InstanceArgs k Γ Δ} →
      UsageInstanceArgs sig γ m ζ as → γ ≤ᶜ m.grade ·ᶜ γ
    -- A pattern of a rule elaborates only when the scope of the parameters is given its first
    -- entry, which the vector `ζ ∙ p` of the conclusion does not give the elaborator.
    | [], _, _, .nil => GradeVector.image_zero m
    | .var :: _, _, _, .var has ha =>
      GradeVector.image_add (usageInstanceArgs has) (GradeVector.image_smul_odot (usage ha))
    | .secondOrder ps _ :: _, _, _, .secondOrder has hB =>
      GradeVector.image_add (usageInstanceArgs has)
        (GradeVector.image_smul_odot (GradeVector.image_of_extendParams ps (usage hB)))
  usageTelescope {sig : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
      {γ : GradeVector Γ.length} {m : Mode} {Θ : Telescope k Γ ps} :
      UsageTelescope sig γ m Θ → γ ≤ᶜ m.grade ·ᶜ γ
    | .nil (m := m) => GradeVector.image_zero m
    | .cons hA hΘ =>
      GradeVector.image_add (GradeVector.image_smul_odot (usage hA))
        (GradeVector.image_of_extend (usageTelescope hΘ))
    | .sub h hle => GradeVector.image_of_le hle (usageTelescope h)

end Sic.Core
