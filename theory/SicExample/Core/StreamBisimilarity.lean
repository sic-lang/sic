module

public import SicExample.Core.Coinduction
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Prelude

/-!
# Equality of Bisimilar Streams

This module derives from the rule `(coind)` that two streams that a bisimilarity relates are equal,
one of the two uses on which RFC 36 rests its choice of one rule of coinduction.
The stream is a codata type whose destructor `tail` is recursive, so that the relation that the rule
takes is the bisimilarity itself.
-/

@[expose] public section

namespace SicExample.Core

open Sic.Core Sic.Grading

/-! ## Declaration -/

/-- The ownership of the results of the destructors of the streams, which states nothing. -/
abbrev Stream.ownership : ResultOwnership Grade 0 :=
  ⟨some .unrestrictedUnrestricted, fun _ => none⟩

/-- `Stream ⊕ ∅ ≔ head : (ε : () ⊢ A : s_l ◀ ωωᵖ) ▶ p; 00ᵖ ◀ ωωᵖ |
tail : (ε : () ⊢ Stream.{s; l; p, q} A : U_l ◀ ωωᵖ) ▶ q; 00ᵖ ◀ ωωᵖ`, the type of the streams, whose
destructor `tail` is recursive. -/
def Stream.codata : CodataType 1 2 1 [.var] where
  name := "Stream"
  positive _ := false
  destructors := ["head", "tail"]
  body ι := .cons (ι.grades 0) .zero .unrestrictedUnrestricted .nil [] (.var₀ .zero)
    ⟨ι.sorts 0, .var 0⟩ Stream.ownership
    (.cons (ι.grades 1) .zero .unrestrictedUnrestricted .nil []
      (.inst "Stream" [ι.sorts 0] [.var 0] [ι.grades 0, ι.grades 1]
        (.snoc (e := .var) .nil (.var₀ (.succ .zero))))
      ⟨.type, .var 0⟩ Stream.ownership .nil)

/-- `codata.{s; l; p, q | s = Ω → ⌞p⌟ ≠ 11ᵐ} (A : s_l) : U_l where Stream ⊕ ∅ ≔ …`: the streams
of elements of `A`, of any sort, the head used with the grade `p` and the tail with the grade `q`;
the constraint admits the instances where a proposition `A` has a grade without use at run time,
which the formation requires. -/
def Stream.declaration : TypeDeclaration where
  sorts := 1
  levels := 1
  grades := 2
  constraint ι := ι.sorts 0 = .prop → (ι.grades 0).mode ≠ .oneOne
  uniformScope := [.var]
  varying := 0
  params ι := Context.empty.var (.sort ⟨ι.sorts 0, .var 0⟩)
  sort _ := ⟨.type, .var 0⟩
  body := .codata [Stream.codata]

variable {sig : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ}

theorem Stream.wfTypeDeclaration (h : WfSig sig)
    (fresh : ∀ e ∈ sig, ∀ D ∈ Stream.declaration.names, D ∉ e.names) :
    WfTypeDeclaration sig Stream.declaration :=
  have hctx := fun ι : Instance 1 2 =>
    WfCtx.var (WfType.ofSort (HasType.sort (k := 1) (.empty h) ⟨ι.sorts 0, .var 0⟩))
  .codata (Ts := _) rfl ⟨⟨fun _ => .type, fun _ => .zero⟩, nofun⟩ (fun ι _ => hctx ι)
    (fun ι hι T hT => by
      obtain rfl := List.mem_singleton.1 hT
      have hA : HasType sig (Stream.declaration.params ι) (.var₀ .zero)
          (.sort ⟨ι.sorts (0 : Fin 1), .var (0 : Fin 1)⟩) :=
        .var (hctx ι) .zero
      have hhead : WfCtx sig ((Stream.declaration.params ι).secondOrder (ps := []) .nil
          (.var₀ .zero) Stream.ownership) :=
        .secondOrder (WfType.ofSort hA)
      exact .cons rfl rfl (.nil (hctx ι)) hA ⟨nofun, Level.preorder.refl _⟩ hι
        (.recursive (decl := Stream.declaration) (ι := ι) (D := "Stream") (ps := []) (ds := .nil)
          (bs := .nil) (κ := ⟨.type, .var (0 : Fin 1)⟩) (List.mem_singleton_self _) (.nil hhead)
          (.nil hhead) nofun (.nil hhead)))
    (fun _ _ T hT _ x hx => by
      obtain rfl := List.mem_singleton.1 hT
      exact nomatch hx)
    (fun T hT => by
      obtain rfl := List.mem_singleton.1 hT
      decide)
    fresh (fun T hT _ _ hi => by
      obtain rfl := List.mem_singleton.1 hT
      exact nomatch hi)
    (fun T hT _ => by
      obtain rfl := List.mem_singleton.1 hT
      exact ⟨by simp only [Term.LevelsBounded], .of_mem (D := "Stream") rfl (.head _), trivial⟩)
    fun T hT _ _ => by
      obtain rfl := List.mem_singleton.1 hT
      exact ⟨rfl, rfl⟩

/-- The signature that declares the streams alone is well formed. -/
theorem Stream.wfSig : WfSig [.typeDeclaration Stream.declaration] :=
  .typeDeclaration (Stream.wfTypeDeclaration .empty nofun) (by decide)
    fun _ _ h => nomatch List.mem_singleton.1 h

/-- The case of the destructor `head`. -/
def Stream.headCase (ι : Instance 1 2) : Stream.declaration.CodataCase ι where
  i := 0
  j := 0
  T' := Stream.codata
  d := "head"
  p := _
  q := _
  ς := _
  ps₁ := _
  Ξ := _
  Θ := _
  B := _
  ψ := _
  hi := rfl
  hd := .here

/-- The case of the destructor `tail`. -/
def Stream.tailCase (ι : Instance 1 2) : Stream.declaration.CodataCase ι where
  i := 1
  j := 0
  T' := Stream.codata
  d := "tail"
  p := _
  q := _
  ς := _
  ps₁ := _
  Ξ := _
  Θ := _
  B := _
  ψ := _
  hi := rfl
  hd := .there .here

theorem Stream.eq_case {ι : Instance 1 2} (c : Stream.declaration.CodataCase ι) :
    c = Stream.headCase ι ∨ c = Stream.tailCase ι := by
  obtain ⟨i, j, T', d, _, _, _, _, _, _, _, _, hi, hd⟩ := c
  have hT : T' = Stream.codata := by
    match i with
    | 0 => exact (congrArg (·.2.1) (Option.some.inj hi)).symm
    | 1 => exact (congrArg (·.2.1) (Option.some.inj hi)).symm
    | i + 2 => cases hi
  subst hT
  cases hd with
  | here =>
    match i with
    | 0 =>
      cases hi
      exact .inl rfl
    | 1 => exact absurd (show (("tail" : String) : Name) = ("head" : String) from
        congrArg (·.2.2) (Option.some.inj hi)) (by decide)
    | i + 2 => cases hi
  | there hd =>
    cases hd with
    | here =>
      match i with
      | 0 => exact absurd (show (("head" : String) : Name) = ("tail" : String) from
        congrArg (·.2.2) (Option.some.inj hi)) (by decide)
      | 1 =>
        cases hi
        exact .inr rfl
      | i + 2 => cases hi
    | there hd => cases hd

/-! ## Terms -/

/-- The argument `A` of an instance of the streams. -/
abbrev Stream.args (A : Term k Γ) : InstanceArgs k Γ Stream.declaration.scope :=
  .snoc (e := .var) .nil A

/-- `Stream.{s; l; p, q} A`: the streams of elements of the type `A` of the sort `κ = s_l`. -/
abbrev Stream.type (κ : Universe k) (p q : Grade) (A : Term k Γ) : Term k Γ :=
  .inst "Stream" [κ.quality] [κ.level] [p, q] (Stream.args A)

/-- `t.(T.head)`: the head of the stream `t` of the type `T = Stream.{s; l; p, q} A`. -/
abbrev Stream.head (κ : Universe k) (p q : Grade) (A t : Term k Γ) : Term k Γ :=
  .obs "Stream" [κ.quality] [κ.level] [p, q] (Stream.args A) t "head" .nil

/-- `t.(T.tail)`: the tail of the stream `t` of the type `T = Stream.{s; l; p, q} A`. -/
abbrev Stream.tail (κ : Universe k) (p q : Grade) (A t : Term k Γ) : Term k Γ :=
  .obs "Stream" [κ.quality] [κ.level] [p, q] (Stream.args A) t "tail" .nil

/-- The proof by coinduction of the equality of the streams `t` and `u`, by the relation `R`, the
proof `r` that it relates them, and the proofs `h` and `h'` that two streams that it relates have
equal heads and related tails. -/
abbrev Stream.bisimilar (κ : Universe k) (p q : Grade) (A : Term k Γ) (R : Term k (Γ.extend 2))
    (t u r : Term k Γ) (h h' : Term k (Γ.extend 3)) : Term k Γ :=
  .coind "Stream" [κ.quality] [κ.level] [p, q] (Stream.args A) t u 0 (.cons R .nil) r
    (.cons 0 3 0 h (.cons 0 3 0 h' .nil))

/-! ## Equality -/

theorem Stream.asMany {κ : Universe k} {p q : Grade} :
    Stream.declaration.AsMany [κ.quality] [κ.level] [p, q] :=
  ⟨⟨rfl, rfl⟩, rfl⟩

/-- Two streams `t` and `u` that the relation `R` relates, by the proof `r`, are equal when two
streams that it relates have equal heads, by the proof `h`, and related tails, by the proof `h'`. -/
theorem Stream.hasType_bisimilar (hd : .typeDeclaration Stream.declaration ∈ sig)
    {κ κ' : Universe k} {l : Level k} {p q : Grade} {A t u r : Term k Γ} {R : Term k (Γ.extend 2)}
    {h h' : Term k (Γ.extend 3)} (hS : HasType sig ctx (Stream.type κ p q A) (.sort κ'))
    (ht : HasType sig ctx t (Stream.type κ p q A)) (hu : HasType sig ctx u (Stream.type κ p q A))
    (hR : HasType sig (twoTerms ctx (Stream.type κ p q A)) R (.sort ⟨.prop, l⟩))
    (hr : HasType sig ctx r (R.relationAt (ps := []) .nil t u))
    (hhead : HasType sig ((twoTerms ctx (Stream.type κ p q A)).var R) h
      (.equality κ.quality κ.level (A.rename (Ren.weakenN 3))
        (Stream.head κ p q (A.rename (Ren.weakenN 3)) (.var₀ (.succ (.succ .zero))))
        (Stream.head κ p q (A.rename (Ren.weakenN 3)) (.var₀ (.succ .zero)))))
    (htail : HasType sig ((twoTerms ctx (Stream.type κ p q A)).var R) h'
      ((R.rename (Ren.liftN 2 (Ren.weakenN 3))).relationAt (ps := []) .nil
        (Stream.tail κ p q (A.rename (Ren.weakenN 3)) (.var₀ (.succ (.succ .zero))))
        (Stream.tail κ p q (A.rename (Ren.weakenN 3)) (.var₀ (.succ .zero))))) :
    HasType sig ctx (Stream.bisimilar κ p q A R t u r h h')
      (.equality .type κ.level (Stream.type κ p q A) t u) := by
  obtain ⟨hI, _, hadm, has⟩ := hS.inst_inv_of_mem hd (List.mem_singleton_self _)
  have hA : HasType sig ctx A (.sort κ) := by
    change HasInstanceArgs sig ctx (Stream.args A) (Context.empty.var (.sort κ)) at has
    cases has with
    | var _ hA => exact hA
  have hA₃ := stableUnderRenaming.hasType hA
    (typedRen_related (WfType.ofSort hR) (WfType.ofSort hS))
  have hb : (Stream.args A).boundVarying Stream.declaration.varying = Stream.args A :=
    InstanceArgs.boundVarying_zero _
  have hw : (A.rename (Ren.weakenN (Γ := Γ) 2)).rename Ren.weaken =
      A.rename (Ren.weakenN (Γ := Γ) 3) :=
    Term.rename_rename_of (fun _ => rfl) A
  have ho : ∀ (x : Var (Γ.extend 2) .var) (d : Name),
      ((Term.var₀ x : Term k (Γ.extend 2)).observation "Stream" [κ.quality] [κ.level] [p, q]
        ((Stream.args A).rename (Ren.weakenN 2)) d []).rename (Ren.liftN 0 Ren.weaken) =
      .obs "Stream" [κ.quality] [κ.level] [p, q] (Stream.args (A.rename (Ren.weakenN 3)))
        (.var₀ (.succ x)) d .nil := fun x d => by
    have hA : (((A.rename (Ren.weakenN (Γ := Γ) 2)).rename (Ren.weakenN 0)).rename
        (Ren.liftN 0 Ren.weaken)) = A.rename (Ren.weakenN (Γ := Γ) 3) :=
      (congrArg _ (Term.rename_rename_of (fun _ => rfl) A)).trans
        (Term.rename_rename_of (fun _ => rfl) A)
    exact congrArg (fun A => Term.obs "Stream" [κ.quality] [κ.level] [p, q] (Stream.args A)
      (.var₀ (.succ x)) d .nil) hA
  -- The premises read the arguments of the instance under a renaming that weakens by no variable,
  -- equal to them but not by computation, so each is proved for any arguments equal to them.
  refine hasType_coind_same (decl := Stream.declaration) (T := Stream.codata) (h' := 0)
    (κs := fun _ => κ) (l' := l) ⟨hd, List.mem_singleton_self _, rfl⟩ hI hadm has rfl rfl rfl ?_ ht
    hu hr (fun c => ?_) (fun c => ?_) rfl (fun c => ?_) ?_ ?_ ?_
  · intro j T' A' hj hA'
    match j with
    | 0 =>
      cases hj
      cases hA'
      dsimp only [TypeDeclaration.AsMany.coindContext, TypeDeclaration.AsMany.typeAt]
      rw [hb]
      exact hR
  · obtain rfl | rfl := Stream.eq_case c <;> rfl
  · obtain rfl | rfl := Stream.eq_case c <;> rfl
  · obtain rfl | rfl := Stream.eq_case c
    · exact ⟨h, rfl⟩
    · exact ⟨h', rfl⟩
  · intro c A' hA' hn
    obtain rfl | rfl := Stream.eq_case c
    · cases hA'
      have hresult : ∀ as : InstanceArgs k Γ Stream.declaration.scope, as = Stream.args A →
          HasType sig ((twoTerms ctx (.inst "Stream" [κ.quality] [κ.level] [p, q] as)).var R)
            (((as.rename (Ren.weakenN 2)).toSubst .zero).rename (Ren.liftN 0 Ren.weaken))
            (.sort κ) := by
        rintro _ rfl
        exact hw ▸ hA₃
      exact hresult _ hb
    · exact nomatch hn
  · intro c A' g hA' hn hg
    obtain rfl | rfl := Stream.eq_case c
    · cases hA'
      cases hg
      have hbranch : ∀ as : InstanceArgs k Γ Stream.declaration.scope, as = Stream.args A →
          HasType sig ((twoTerms ctx (.inst "Stream" [κ.quality] [κ.level] [p, q] as)).var R) h
            (.equality κ.quality κ.level
              (((as.rename (Ren.weakenN 2)).toSubst .zero).rename (Ren.liftN 0 Ren.weaken))
              (((Term.var₀ (.succ .zero) : Term k (Γ.extend 2)).observation "Stream" [κ.quality]
                [κ.level] [p, q] (as.rename (Ren.weakenN 2)) "head" []).rename
                  (Ren.liftN 0 Ren.weaken))
              (((Term.var₀ .zero : Term k (Γ.extend 2)).observation "Stream" [κ.quality]
                [κ.level] [p, q] (as.rename (Ren.weakenN 2)) "head" []).rename
                  (Ren.liftN 0 Ren.weaken))) := by
        rintro _ rfl
        exact (congrArg (HasType sig _ h) (congr (congr (congrArg
          (Term.equality κ.quality κ.level) hw) (ho _ _)) (ho _ _))).mpr hhead
      exact hbranch _ hb
    · exact nomatch hn
  · intro c A' g D' j' A'' qsR lsR psR asR hA' hn hj hA'' hB hg
    obtain rfl | rfl := Stream.eq_case c
    · exact nomatch hn
    · cases hA'
      cases hn
      cases hj
      cases hA''
      cases hg
      have hbranch : ∀ as : InstanceArgs k Γ Stream.declaration.scope, as = Stream.args A →
          HasType sig ((twoTerms ctx (.inst "Stream" [κ.quality] [κ.level] [p, q] as)).var R) h'
            ((R.rename (Ren.liftN 2 (Ren.weakenN 3))).relationAt (ps := []) .nil
              (((Term.var₀ (.succ .zero) : Term k (Γ.extend 2)).observation "Stream" [κ.quality]
                [κ.level] [p, q] (as.rename (Ren.weakenN 2)) "tail" []).rename
                  (Ren.liftN 0 Ren.weaken))
              (((Term.var₀ .zero : Term k (Γ.extend 2)).observation "Stream" [κ.quality]
                [κ.level] [p, q] (as.rename (Ren.weakenN 2)) "tail" []).rename
                  (Ren.liftN 0 Ren.weaken))) := by
        rintro _ rfl
        exact (congrArg (HasType sig _ h') (congr (congrArg (Term.relationAt (ps := [])
          (R.rename (Ren.liftN 2 (Ren.weakenN 3))) .nil) (ho _ _)) (ho _ _))).mpr htail
      exact hbranch _ hb

end SicExample.Core
