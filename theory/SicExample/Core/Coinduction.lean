module

public import Sic.Core.Typing.Renaming

/-!
# Coinduction at the Same Arguments

This module derives from the rule `(coind)` its form for a block whose destructors have the same
telescope and the same result at the two terms, as those of the functions and of the streams do.
The branches of such a block bind the arguments of their destructor once and no hypothesis on them,
so that only the premises on these branches remain.
-/

@[expose] public section

namespace SicExample.Core

open Sic.Core Sic.Grading

/-! ## Context of the Two Terms

The relation is a proposition in the context extended by two terms of the type, and the branches are
terms in this context extended by the hypothesis that it relates them, where the types and the terms
of the context `Γ` are weakened. -/

section TwoTerms

variable {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {T : Term k Γ}
  {R : Term k (Γ.extend 2)}

/-- `Γ, x₁ : T, x₂ : T`: the context `ctx` extended by two terms of the type `T`. -/
abbrev twoTerms (ctx : Context k Γ) (T : Term k Γ) : Context k (Γ.extend 2) :=
  (ctx.var T).var (T.rename Ren.weaken)

theorem typedRen_twoTerms (hT : WfType sig ctx T) :
    TypedRen sig (twoTerms ctx T) (Ren.weakenN 2) ctx :=
  have h := TypedRen.weaken (.var hT)
  (TypedRen.weaken (.var (stableUnderRenaming.wfType hT h))).comp h

/-- The two terms are of the type `T`. -/
theorem hasType_twoTerms (hT : WfType sig ctx T) :
    HasType sig (twoTerms ctx T) (.var₀ (.succ .zero)) (T.rename (Ren.weakenN 2)) ∧
      HasType sig (twoTerms ctx T) (.var₀ .zero) (T.rename (Ren.weakenN 2)) :=
  have hw : (T.rename Ren.weaken).rename Ren.weaken = T.rename (Ren.weakenN (Γ := Γ) 2) :=
    Term.rename_rename_of (fun _ => rfl) T
  have hctx := (typedRen_twoTerms hT).wfCtx
  ⟨hw ▸ .var hctx (.succVar .zero), hw ▸ .var hctx .zero⟩

theorem typedRen_related (hR : WfType sig (twoTerms ctx T) R) (hT : WfType sig ctx T) :
    TypedRen sig ((twoTerms ctx T).var R) (Ren.weakenN 3) ctx :=
  (TypedRen.weaken (.var hR)).comp (typedRen_twoTerms hT)

/-- The two terms are of the type `T` under the hypothesis that the relation `R` relates them. -/
theorem hasType_related (hR : WfType sig (twoTerms ctx T) R) (hT : WfType sig ctx T) :
    HasType sig ((twoTerms ctx T).var R) (.var₀ (.succ (.succ .zero)))
        (T.rename (Ren.weakenN 3)) ∧
      HasType sig ((twoTerms ctx T).var R) (.var₀ (.succ .zero)) (T.rename (Ren.weakenN 3)) :=
  have hw : (T.rename (Ren.weakenN (Γ := Γ) 2)).rename Ren.weaken =
      T.rename (Ren.weakenN (Γ := Γ) 3) :=
    Term.rename_rename_of (fun _ => rfl) T
  have hα := TypedRen.weaken (.var hR)
  ⟨hw ▸ stableUnderRenaming.hasType (hasType_twoTerms hT).1 hα,
    hw ▸ stableUnderRenaming.hasType (hasType_twoTerms hT).2 hα⟩

end TwoTerms

/-! ## Rule

The premises of the rule on the hypotheses of the equality of the telescopes, of the arguments and
of the results are void, and the others are those below. -/

/-- `Γ, Θ_{Δ'_nu}, x₁ : T_j, x₂ : T_j, y : A_j, Θ_1ji`: the context of the branch of the case `c`,
whose telescope is the same at the two terms, with the relation `A'` of the type of the case. -/
abbrev sameBranch {k : Nat} {Γ : Scope} {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps) (ctx : Context k Γ)
    (as : InstanceArgs k Γ decl.scope) (c : decl.CodataCase hI.inst)
    (A' : Term k ((Γ.extend decl.varyingParams.length).extend 2)) :
    CoindBranch k (Γ.extend decl.varyingParams.length) c.ps₁.length :=
  ((hI.coindContext ctx as c.T'.name).var A').coindSame (hI.coindTelescope c as (.succ .zero))

/-- The rule `(coind)` for a block whose destructors have the same telescope and the same result at
the two terms: the branch of a destructor that is not recursive proves the observations of the two
terms equal, and that of a recursive destructor proves that the relation relates them. -/
theorem hasType_coind_same {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {l' : Level k}
    {t₁ t₂ t : Term k Γ} {As : Terms k ((Γ.extend decl.varyingParams.length).extend 2)}
    {gs : DestructorBranches k Γ} {h' : Nat}
    {A : Term k ((Γ.extend decl.varyingParams.length).extend 2)} {κs : Nat → Universe k}
    (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    (has : HasInstanceArgs sig ctx as hI.params)
    (hh : decl.codataTypes[h']? = some T) (hA : As.get h' = some A)
    (hAl : As.length = decl.codataTypes.length)
    (hAt : ∀ j T' A', decl.codataTypes[j]? = some T' → As.get j = some A' →
      HasType sig (hI.coindContext ctx as T'.name) A' (.sort ⟨.prop, l'⟩))
    (ht₁ : HasType sig ctx t₁ (.inst D qs ls ps as))
    (ht₂ : HasType sig ctx t₂ (.inst D qs ls ps as))
    (ht : HasType sig ctx t (A.relationAt (as.varying decl.varying) t₁ t₂))
    (hΘ : ∀ c : decl.CodataCase hI.inst,
      hI.coindTelescope c as (.succ .zero) = hI.coindTelescope c as .zero)
    (hB : ∀ c : decl.CodataCase hI.inst,
      hI.coindResult c as (.succ .zero) = hI.coindResult c as .zero)
    (hgl : gs.length = decl.codataCases.length)
    (hgs : ∀ c : decl.CodataCase hI.inst,
      ∃ g, gs.get c.i = some ⟨decl.varyingParams.length, 3, c.ps₁.length, g⟩)
    (hBt : ∀ (c : decl.CodataCase hI.inst) A', As.get c.j = some A' →
      c.B.blockName decl.names = none →
      HasType sig (sameBranch hI ctx as c A').ctx
        ((hI.coindResult c as (.succ .zero)).rename (sameBranch hI ctx as c A').emb₁)
        (.sort (κs c.i)))
    (hgt : ∀ (c : decl.CodataCase hI.inst) A' g, As.get c.j = some A' →
      c.B.blockName decl.names = none →
      gs.get c.i = some ⟨decl.varyingParams.length, 3, c.ps₁.length, g⟩ →
      HasType sig (sameBranch hI ctx as c A').ctx g
        ((sameBranch hI ctx as c A').obsEq (κs c.i) (hI.coindResult c as (.succ .zero))
          (hI.coindObservation c as (.succ .zero)) (hI.coindObservation c as .zero)))
    (hgr : ∀ (c : decl.CodataCase hI.inst) A' g (D' : Name) (j' : Nat) A'' (qsR : List Quality)
      (lsR : List (Level k)) (psR : List Grade)
      (asR : InstanceArgs k (((Γ.extend decl.varyingParams.length).extend 2).extend c.ps₁.length)
        decl.scope), As.get c.j = some A' →
      c.B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
      As.get j' = some A'' → hI.coindResult c as .zero = .inst D' qsR lsR psR asR →
      gs.get c.i = some ⟨decl.varyingParams.length, 3, c.ps₁.length, g⟩ →
      HasType sig (sameBranch hI ctx as c A').ctx g
        ((sameBranch hI ctx as c A').relAt (Ren.weakenN _) A'' (asR.varying decl.varying)
          (hI.coindObservation c as (.succ .zero)) (hI.coindObservation c as .zero))) :
    HasType sig ctx (.coind D qs ls ps as t₁ t₂ decl.varyingParams.length As t gs)
      (.equality hI.sort.quality hI.sort.level (.inst D qs ls ps as) t₁ t₂) := by
  have hsame : ∀ b : CoindBranchAt ctx hI as As, b.cb = sameBranch hI ctx as b.c b.A' :=
    fun ⟨c, _, _, _, hcb⟩ => by
      cases hcb with
      | same => rfl
      | differ hc => exact absurd (hΘ c) hc
  have hBb : ∀ b : CoindBranchAt ctx hI as As,
      (hI.coindResult b.c as (.succ .zero)).rename b.cb.emb₁ =
        (hI.coindResult b.c as .zero).rename b.cb.emb₂ := fun b => by
    rw [hsame b, hB b.c]
    rfl
  refine .coind (κs := κs) h hI hadm (fun ⟨c, hc⟩ => absurd (hΘ c) hc) has hh hA hAl hAt ht₁ ht₂ ht
    (fun c hc => absurd (hΘ c) hc) hgl ?_ (fun b hb => absurd (hBb b) hb) ?_
    (fun b _ hb => absurd (hBb b) hb) ?_ (fun b _ _ hb => absurd (hBb b) hb) ?_
    (fun b _ _ _ _ _ _ _ _ _ _ _ _ hb => absurd (hBb b) hb)
  · rintro ⟨c, A', hA', cb, hcb⟩ _
    obtain rfl : cb = sameBranch hI ctx as c A' := hsame ⟨c, A', hA', cb, hcb⟩
    exact hgs c
  · rintro ⟨c, A', hA', cb, hcb⟩ hn
    obtain rfl : cb = sameBranch hI ctx as c A' := hsame ⟨c, A', hA', cb, hcb⟩
    exact hBt c A' hA' hn
  · rintro ⟨c, A', hA', cb, hcb⟩ g hn _ hg
    obtain rfl : cb = sameBranch hI ctx as c A' := hsame ⟨c, A', hA', cb, hcb⟩
    exact (congrArg (HasType sig _ · _) (Term.rename_id_of (fun _ => rfl) g)).mpr
      (hgt c A' g hA' hn hg)
  · rintro ⟨c, A', hA', cb, hcb⟩ D' j' A'' qsR lsR psR asR g hD hj hA'' hR _ hg
    obtain rfl : cb = sameBranch hI ctx as c A' := hsame ⟨c, A', hA', cb, hcb⟩
    exact (congrArg (HasType sig _ · _) (Term.rename_id_of (fun _ => rfl) g)).mpr
      (hgr c A' g D' j' A'' qsR lsR psR asR hA' hD hj hA'' hR hg)

end SicExample.Core
