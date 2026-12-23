module

public import Sic.Core.Resumption.Unfolding
public import Sic.Core.Substitution.Closed
import Sic.Core.Nesting.Relation
import Sic.Core.Resumption.Shift
import Sic.Core.Substitution.Nesting

/-!
# Agreement of the Resumed Nestings

This module relates the resumed nesting of a type, which the erasure reads, to the nesting at which
a term of the type resumes its positions: they agree when they have the same positions, and when at
each instance that has a map the resumed nesting gives each destructor or each field the index and
the grade of the declaration and a resumed nesting that agrees with the nesting of its type.
The agreement is stated at any positions, and at any resumed nestings of these positions, so that it
holds as well below a map, where the types of the block of this map are positions.
The operations on the resumed nestings that change at most the types of the blocks of the maps
around them, such as the shift and the unfolding, keep the agreement.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Agreement -/

/-- The resumed nestings at the positions below a map: a position out of the map holds one of its
resumed nestings out of the map, `G`, below this map, and a type of the block of the map, whose
types are named `names`, holds itself, when it is one of the types `S`. -/
abbrev ResumedNest.innerLeaf {β : Type} (G : β → ResumedNest → Prop) (S : Name → Prop)
    (names : List Name) : β ⊕ Name → ResumedNest → Prop :=
  Sum.elim (fun b ϰ => ∃ ϰ₀, G b ϰ₀ ∧ ϰ = ϰ₀.shift)
    fun D ϰ => S D ∧ ϰ = .self 0 (names.idxOf D)

mutual

/-- The resumed nesting `ϰ` agrees with the nesting `λ` of the closed type `A`, whose positions `β`
hold the resumed nestings `G`, in the signature `sig`: both have the same positions, and at each
instance that has a map, `ϰ` gives each destructor of the block, or each constructor and each of its
fields, the index and the grade that the declaration gives it and a resumed nesting that agrees with
the nesting of its type, below this map.
The positions below the map of an instance are those of its arguments and the types of its block,
`ResumedNest.innerLeaf`.
The step of an instance holds at its uniform arguments and at any arguments of the parameters that
vary, since the recursive destructors and the recursive fields read the block at other such
arguments. -/
inductive ResumedNest.Agrees (sig : Signature) :
    {β : Type} → (β → ResumedNest → Prop) → ResumedNest → Nest β → Term 0 [] → Prop where
  /-- No position. -/
  | plain {β : Type} {G : β → ResumedNest → Prop} {A : Term 0 []} :
      ResumedNest.Agrees sig G .plain .plain A
  /-- A position, which holds the resumed nesting. -/
  | direct {β : Type} {G : β → ResumedNest → Prop} {ϰ : ResumedNest} {b : β} {A : Term 0 []}
      (h : G b ϰ) : ResumedNest.Agrees sig G ϰ (.direct b) A
  /-- An instance of a codata type `D` that has a map, whose types `S` of the block hold `D` and
  every type that their destructors reach. -/
  | codata {β : Type} {G : β → ResumedNest → Prop} {νs : List (Nest β)} {A : Term 0 []}
      {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {ds : ResumedNestCases}
      (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as) (S : Name → Prop) (hD : S D)
      (hget : ∀ c : decl.CodataCase hI.inst, S c.T'.name →
        ∃ ϰ, ds.get c.i = some (c.j, c.p, ϰ))
      (step : ∀ c : decl.CodataCase hI.inst, S c.T'.name →
        ∀ ϰ, ds.get c.i = some (c.j, c.p, ϰ) →
        ∀ (bs : Args 0 [] decl.varyingParams)
          (o : Name → (ps' : List Parameter) → Term 0 (Scope.extend [] ps'.length))
          (ts : Args 0 [] c.ps₁),
        ResumedNest.Agrees sig (ResumedNest.innerLeaf G S decl.names) ϰ
          (c.B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN c.ps₁.length (c.hd.nesting (innerNesting νs))))
          ((c.B.substLevels hI.levelSubst).subst
            (Subst.append (c.hd.obsSubst o ((as.uniform decl.varying).withVarying bs).toSubst)
              ts.toSubst))) :
      ResumedNest.Agrees sig G (.codata ds (decl.names.idxOf D)) (.inst νs) A
  /-- An instance of a data type whose block has a map. -/
  | data {β : Type} {G : β → ResumedNest → Prop} {νs : List (Nest β)} {A : Term 0 []}
      {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] decl.scope}
      {cs : ResumedNestCtors}
      (h : sig.HasDataType D decl T) (hI : decl.AsMany qs ls ps)
      (hA : A = .inst D qs ls ps as)
      (hget : ∀ c : decl.DataCase, ∃ fs, cs.get c.i = some (c.j, fs))
      (step : ∀ (c : decl.DataCase) (fs : ResumedNestFields), cs.get c.i = some (c.j, fs) →
        ∀ bs : Args 0 [] decl.varyingParams,
        ResumedNestFields.Agrees sig (ResumedNest.innerLeaf G (fun _ => True) decl.names)
          (Nest.marks decl.names .inr) (innerNesting νs)
          ((c.con.fields hI.inst).substLevels hI.levelSubst)
          ((as.uniform decl.varying).withVarying bs).toSubst fs) :
      ResumedNest.Agrees sig G (.data cs (decl.names.idxOf D)) (.inst νs) A

/-- The resumed nestings `fs` of the fields of a constructor agree with the nestings of the types of
the telescope `Θ` of these fields, at the marks `m` of the types of the block and the nestings `ν`
of the variables, under the substitution `θ`, for any terms of the fields: `ResumedNest.Agrees`
at each field, with its grade. -/
inductive ResumedNestFields.Agrees (sig : Signature) :
    {β : Type} → (β → ResumedNest → Prop) → (Name → Option β) → {Γ : Scope} → Nesting β Γ →
      {ps : List Parameter} → Telescope 0 Γ ps → Subst 0 [] Γ → ResumedNestFields → Prop where
  /-- No field. -/
  | nil {β : Type} {G : β → ResumedNest → Prop} {m : Name → Option β} {Γ : Scope}
      {ν : Nesting β Γ} {θ : Subst 0 [] Γ} :
      ResumedNestFields.Agrees sig G m @ν .nil @θ .nil
  /-- A field and the fields after it. -/
  | cons {β : Type} {G : β → ResumedNest → Prop} {m : Name → Option β} {Γ : Scope}
      {ν : Nesting β Γ} {θ : Subst 0 [] Γ} {q : Grade} {p : Parameter} {ps : List Parameter}
      {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {ϰ : ResumedNest} {fs : ResumedNestFields}
      (h : ResumedNest.Agrees sig G ϰ (A.nest m @ν) (A.subst θ))
      (hs : ∀ t, ResumedNestFields.Agrees sig G m (Nesting.lift @ν) Θ
        (Subst.snoc (e := .var) θ t) fs) :
      ResumedNestFields.Agrees sig G m @ν (.cons q p A Θ) @θ (.cons p.usage ϰ fs)

end

variable {sig : Signature}

/-! ## Operations below the Maps -/

/-- The operations `φ` on the resumed nestings and `φs` on those of the fields change at most the
types of the blocks of the maps around them, where their first argument counts the maps of a resumed
nesting that have been crossed: the shift and the unfolding are such operations. -/
structure ResumedNest.Operation (φ : Nat → ResumedNest → ResumedNest)
    (φs : Nat → ResumedNestFields → ResumedNestFields) : Prop where
  /-- A resumed nesting without position is kept. -/
  plain : ∀ d, φ d .plain = .plain
  /-- The cases of an instance of a codata type keep their indexes and their grades. -/
  codata : ∀ d ds j, ∃ ds', φ d (.codata ds j) = .codata ds' j ∧
    ∀ i, ds'.get i = (ds.get i).map fun x => (x.1, x.2.1, φ (d + 1) x.2.2)
  /-- The constructors of an instance of a data type keep their indexes. -/
  data : ∀ d cs j, ∃ cs', φ d (.data cs j) = .data cs' j ∧
    ∀ i, cs'.get i = (cs.get i).map fun x => (x.1, φs (d + 1) x.2)
  /-- A type of the block of a map that has been crossed is kept. -/
  self : ∀ d i j, i < d → φ d (.self i j) = .self i j
  /-- No field is kept. -/
  nil : ∀ d, φs d .nil = .nil
  /-- The fields keep their grades. -/
  cons : ∀ d p ϰ fs, φs d (.cons p ϰ fs) = .cons p (φ d ϰ) (φs d fs)
  /-- The operation commutes with the shift below one more map. -/
  shift : ∀ d ϰ, φ (d + 1) ϰ.shift = (φ d ϰ).shift

/-- The shift of the resumed nestings is an operation. -/
theorem ResumedNest.Operation.shift_op :
    ResumedNest.Operation (fun d ϰ => ϰ.shift d) fun d fs => fs.shift d where
  plain _ := rfl
  codata d ds _ := ⟨_, rfl, ds.get_shift (d + 1)⟩
  data d cs _ := ⟨_, rfl, cs.get_shift (d + 1)⟩
  self _ _ _ h := by simp only [ResumedNest.shift, h, ↓reduceIte]
  nil _ := rfl
  cons _ _ _ _ := rfl
  shift d ϰ := ϰ.shift_shift (Nat.zero_le d)

/-- The unfolding of a map whose resumed nestings are closed is an operation. -/
theorem ResumedNest.Operation.unfold_op {maps : Nat → ResumedNest}
    (hm : ∀ j c, (maps j).ClosedAt c) :
    ResumedNest.Operation (fun d ϰ => ϰ.unfold maps d) fun d fs => fs.unfold maps d where
  plain _ := rfl
  codata d ds _ := ⟨_, rfl, ds.get_unfold maps (d + 1)⟩
  data d cs _ := ⟨_, rfl, cs.get_unfold maps (d + 1)⟩
  self _ _ _ h := by simp only [ResumedNest.unfold, h, ↓reduceIte]
  nil _ := rfl
  cons _ _ _ _ := rfl
  shift d ϰ := ϰ.unfold_shift_of_le hm (Nat.zero_le d)

theorem ResumedNest.innerLeaf_op {φ : Nat → ResumedNest → ResumedNest}
    {φs : Nat → ResumedNestFields → ResumedNestFields} (hφ : ResumedNest.Operation φ φs)
    {β γ : Type} {G : β → ResumedNest → Prop} {G' : γ → ResumedNest → Prop} {g : β → γ} {d : Nat}
    (hG : ∀ b ϰ, G b ϰ → G' (g b) (φ d ϰ)) (S : Name → Prop) (names : List Name) :
    ∀ b ϰ, ResumedNest.innerLeaf G S names b ϰ →
      ResumedNest.innerLeaf G' S names (Sum.map g id b) (φ (d + 1) ϰ)
  | .inl b, _, ⟨ϰ₀, h, rfl⟩ => ⟨φ d ϰ₀, hG b ϰ₀ h, hφ.shift d ϰ₀⟩
  | .inr _, _, ⟨h, rfl⟩ => ⟨h, hφ.self _ _ _ (Nat.succ_pos d)⟩

theorem innerNesting_mapList {β γ : Type} {Δ : Scope} (g : β → γ) (νs : List (Nest β))
    (e : Scope.Entry) (x : Var Δ e) :
    (innerNesting νs x).map (Sum.map g id) = innerNesting (Nest.mapList g νs) x := by
  rw [innerNesting, Nesting.map, Nest.map_map, innerNesting, Nesting.map, ← Nesting.ofArgs_map,
    Nest.map_map]
  rfl

mutual

/-- An operation keeps the agreement, at the positions that `g` gives, when it takes the resumed
nestings of the positions to those of their image. -/
theorem ResumedNest.Agrees.op {φ : Nat → ResumedNest → ResumedNest}
    {φs : Nat → ResumedNestFields → ResumedNestFields} (hφ : ResumedNest.Operation φ φs)
    {β : Type} {G : β → ResumedNest → Prop} {ϰ : ResumedNest} {ν : Nest β} {A : Term 0 []} :
    ResumedNest.Agrees sig G ϰ ν A → ∀ {γ : Type} {G' : γ → ResumedNest → Prop} (g : β → γ)
      (d : Nat), (∀ b ϰ, G b ϰ → G' (g b) (φ d ϰ)) →
      ResumedNest.Agrees sig G' (φ d ϰ) (ν.map g) A
  | .plain, _, _, _, d, _ => by
    rw [hφ.plain]
    exact .plain
  | .direct h, _, _, _, _, hG => .direct (hG _ _ h)
  | .codata (νs := νs) (decl := decl) (D := D) (ds := ds) h hI hA S hD hget step, _, _, g, d,
      hG => by
    obtain ⟨ds', e, hds⟩ := hφ.codata d ds (decl.names.idxOf D)
    rw [e]
    refine .codata h hI hA S hD (fun c hc => ?_) fun c hc ϰ' hϰ' bs o ts => ?_
    · obtain ⟨ϰ, hϰ⟩ := hget c hc
      exact ⟨φ (d + 1) ϰ, by rw [hds, hϰ]; rfl⟩
    · obtain ⟨ϰ, hϰ⟩ := hget c hc
      rw [hds, hϰ] at hϰ'
      cases hϰ'
      have h := (step c hc ϰ hϰ bs o ts).op hφ (Sum.map g id) (d + 1)
        (ResumedNest.innerLeaf_op hφ hG S decl.names)
      rw [Term.nest_map (Sum.map g id) _ (Nesting.liftN_map _ _ (c.hd.nesting_map _
        (innerNesting_mapList g νs))), Nest.marks_map] at h
      exact h
  | .data (νs := νs) (decl := decl) (D := D) (cs := cs) h hI hA hget step, _, _, g, d, hG => by
    obtain ⟨cs', e, hcs⟩ := hφ.data d cs (decl.names.idxOf D)
    rw [e]
    refine .data h hI hA (fun c => ?_) fun c fs' hfs' bs => ?_
    · obtain ⟨fs, hfs⟩ := hget c
      exact ⟨φs (d + 1) fs, by rw [hcs, hfs]; rfl⟩
    · obtain ⟨fs, hfs⟩ := hget c
      rw [hcs, hfs] at hfs'
      cases hfs'
      exact (step c fs hfs bs).op hφ (Sum.map g id) (d + 1)
        (ResumedNest.innerLeaf_op hφ hG _ decl.names) (Nest.marks_map _ _ _)
        (innerNesting_mapList g νs)

theorem ResumedNestFields.Agrees.op {φ : Nat → ResumedNest → ResumedNest}
    {φs : Nat → ResumedNestFields → ResumedNestFields} (hφ : ResumedNest.Operation φ φs)
    {β : Type} {G : β → ResumedNest → Prop} {m : Name → Option β} {Γ : Scope} {ν : Nesting β Γ}
    {ps : List Parameter} {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ} {fs : ResumedNestFields} :
    ResumedNestFields.Agrees sig G m @ν Θ @θ fs →
    ∀ {γ : Type} {G' : γ → ResumedNest → Prop} (g : β → γ) (d : Nat) {m' : Name → Option γ}
      {ν' : Nesting γ Γ}, (∀ b ϰ, G b ϰ → G' (g b) (φ d ϰ)) → (fun D => (m D).map g) = m' →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν x).map g = ν' x) →
      ResumedNestFields.Agrees sig G' m' @ν' Θ @θ (φs d fs)
  | .nil, _, _, _, d, _, _, _, _, _ => by
    rw [hφ.nil]
    exact .nil
  | .cons (A := A) h hs, _, _, g, d, _, _, hG, hm, hν => by
    rw [hφ.cons]
    refine .cons ?_ fun t => (hs t).op hφ g d hG hm (Nesting.lift_map g hν)
    rw [← hm, ← Term.nest_map g _ hν A]
    exact h.op hφ g d hG

end

/-! ## Agreement out of a Map -/

/-- The resumed nestings at the positions of a resumed nesting that a map has been unfolded from: a
position out of the map holds one of its resumed nestings, `G`, and a type of the block of the map,
whose types are named `names`, holds its resumed nesting in `maps`, when it is one of the types
`S`. -/
abbrev ResumedNest.unfoldedLeaf {β : Type} (G : β → ResumedNest → Prop) (S : Name → Prop)
    (names : List Name) (maps : Nat → ResumedNest) : β ⊕ Name → ResumedNest → Prop :=
  Sum.elim G fun D ϰ => S D ∧ ϰ = maps (names.idxOf D)

theorem ResumedNest.unfold_innerLeaf {β : Type} {G : β → ResumedNest → Prop} {S : Name → Prop}
    {names : List Name} {maps : Nat → ResumedNest} :
    ∀ b ϰ, ResumedNest.innerLeaf G S names b ϰ →
      ResumedNest.unfoldedLeaf G S names maps (id b) (ϰ.unfold maps 0)
  | .inl _, _, ⟨ϰ₀, h, rfl⟩ => (ϰ₀.shift_unfold (maps := maps) 0).symm ▸ h
  | .inr _, _, ⟨h, rfl⟩ => ⟨h, rfl⟩

/-- The agreement of a resumed nesting below a map gives that of its unfolding out of this map. -/
theorem ResumedNest.Agrees.unfold {β : Type} {G : β → ResumedNest → Prop} {S : Name → Prop}
    {names : List Name} {maps : Nat → ResumedNest} (hm : ∀ j c, (maps j).ClosedAt c)
    {ϰ : ResumedNest} {ν : Nest (β ⊕ Name)} {A : Term 0 []}
    (h : ResumedNest.Agrees sig (ResumedNest.innerLeaf G S names) ϰ ν A) :
    ResumedNest.Agrees sig (ResumedNest.unfoldedLeaf G S names maps) (ϰ.unfold maps) ν A := by
  have h := h.op (.unfold_op hm) id 0 (ResumedNest.unfold_innerLeaf (G := G) (S := S))
  rwa [Nest.map_id] at h

/-- `ResumedNest.Agrees.unfold` of the fields of a constructor. -/
theorem ResumedNestFields.Agrees.unfold {β : Type} {G : β → ResumedNest → Prop} {S : Name → Prop}
    {names : List Name} {maps : Nat → ResumedNest} (hm : ∀ j c, (maps j).ClosedAt c)
    {fs : ResumedNestFields} {m : Name → Option (β ⊕ Name)} {Γ : Scope} {ν : Nesting (β ⊕ Name) Γ}
    {ps : List Parameter} {Θ : Telescope 0 Γ ps} {θ : Subst 0 [] Γ}
    (h : ResumedNestFields.Agrees sig (ResumedNest.innerLeaf G S names) m @ν Θ @θ fs) :
    ResumedNestFields.Agrees sig (ResumedNest.unfoldedLeaf G S names maps) m @ν Θ @θ
      (fs.unfold maps 0) :=
  h.op (.unfold_op hm) id 0 (ResumedNest.unfold_innerLeaf (G := G) (S := S))
    (funext fun D => by simp only [Option.map_id_fun, id]) fun _ x => Nest.map_id (ν x)

/-! ## Agreeable Types -/

/-- The resumed nesting `ϰ` agrees with the nesting `λ` of the type `T` at each closed substitution
of its variables. -/
def ResumedNest.Agreeable (sig : Signature) {β : Type} (G : β → ResumedNest → Prop)
    (ϰ : ResumedNest) (ν : Nest β) {Γ : Scope} (T : Term 0 Γ) : Prop :=
  ∀ θ : Subst 0 [] Γ, ResumedNest.Agrees sig G ϰ ν (T.subst θ)

/-- Each of the arguments `ā` of an instance satisfies `ResumedNest.Agreeable` at its resumed
nesting in `ϰs` and its nesting in `λ̄`, the last one first, one of each per argument. -/
def InstanceArgs.Agreeable (sig : Signature) {β : Type} (G : β → ResumedNest → Prop) :
    {Γ Δ : Scope} → List ResumedNest → List (Nest β) → InstanceArgs 0 Γ Δ → Prop
  | _, _, [], [], .nil => True
  | _, _, ϰ :: ϰs, ν :: νs, .snoc as B =>
    ResumedNest.Agreeable sig G ϰ ν B ∧ InstanceArgs.Agreeable sig G ϰs νs as
  | _, _, _, _, _ => False

/-- The resumed nesting of a position of a corecursor of the block whose types are named `names`,
which holds a type of this block. -/
abbrev ResumedNest.positionLeaf (names : List Name) : Name → ResumedNest → Prop :=
  fun D ϰ => ϰ = .direct (names.idxOf D)

/-- The resumed nesting of the result of each case of the block of the codata type `D`, at the
instance of `hqp`, which the erasure of its corecursors reads, names no map around it and agrees
with the nesting of the result of its destructor, at any values of its levels and any substitution
of its variables. -/
def Signature.ResumedNestsAgree (sig : Signature) (D : Name) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Prop :=
  ∀ c : decl.CodataCase hqp.inst, (sig.resumedNestAt D qs ps c.i).ClosedAt 0 ∧
    ∀ (L : Fin decl.levels → Level 0) {Γ' : Scope} (φ : Subst 0 Γ' (c.Ξ.extend c.ps₁.length)),
      ResumedNest.Agreeable sig (ResumedNest.positionLeaf decl.names)
        (sig.resumedNestAt D qs ps c.i) (c.B.blockNest decl.names) ((c.B.substLevels L).subst φ)

end Sic.Core
