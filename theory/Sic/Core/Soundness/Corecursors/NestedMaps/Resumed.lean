module

public import Sic.Core.Soundness.Corecursors.NestedMaps.Placed
public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed.Fields
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Resumption.Positions
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Corecursors.CodataMaps
import Sic.Core.Soundness.Corecursors.DataMaps
import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed.Arguments
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Resumption of the Reduction Along the Nesting

This module proves that a term that the reduction resumes, `Term.Resumed`, at the second one of two
types that hold related types at their positions, is resumed at the first one, `Res`, by what the
reduction does at each position.
The proof is by induction on the positions of the two types, `PosInduction`.
The map of a codata type resumes the result of each destructor in two passes, whose resumptions
compose: the first one resumes the positions of the arguments and gives the types of the block new
states of the map, and the second one resumes these states into the corecursor of the map.
The existence of the second pass is a premise, `Signature.SecondPasses`, since the first pass alone
does not give it.
The map of a data type rebuilds each constructor, whose recursive fields are its recursive results.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

/-! ## Closure of the Resumptions -/

/-- The action of a resumption is closed under the change of the levels of the types and under the
terms that compute alike. -/
def ResumeAction.Closed (sig : Signature) (ι : Interpretation) {β : Type} (a : ResumeAction β) :
    Prop :=
  ∀ b A A' x x' y y', Term.LevelEquiv A A' → Term.Alike sig ι x x' → Term.Alike sig ι y y' →
    a b A x y → a b A' x' y'

theorem Res.congr (hd : sig.Distinct) {k : Prop} {β : Type} {q : β → Nest Name}
    {a : ResumeAction β} (ha : a.Closed sig ι) {ν : Nest β} {A A' t t' w w' : Term 0 []}
    (h : Res sig ι k q a ν A t w) (hA : Term.LevelEquiv A A') (ht : Term.Alike sig ι t t')
    (hw : Term.Alike sig ι w w') : Res sig ι k q a ν A' t' w' := by
  cases h with
  | plain h =>
    exact .plain (h.imp (·.levelEquiv hd hA) fun h z => ((hw z).symm.trans (h z)).trans (ht z))
  | direct h => exact .direct (ha _ _ _ _ _ _ _ hA ht hw h)
  | codata h hI e hκ Z hZ hl hk hv step =>
    subst e
    obtain ⟨_, _, rfl, hls, _⟩ := hA.inst_inv_left
    exact .codata h (hI.levelEquiv hls) rfl hκ Z (hl _ _ _ _ _ _ _ hA ht hw hZ) hl hk hv step
  | codataProp h hI e hκ Z hZ hl hk O hO step =>
    subst e
    obtain ⟨_, _, rfl, hls, _⟩ := hA.inst_inv_left
    exact .codataProp h (hI.levelEquiv hls) rfl hκ Z (hl _ _ _ hA hZ) hl hk O hO step
  | data h hI e hκ Z hZ hl hk hv step =>
    subst e
    obtain ⟨_, _, rfl, hls, _⟩ := hA.inst_inv_left
    exact .data h (hI.levelEquiv hls) rfl hκ Z (hl _ _ _ _ _ _ _ hA ht hw hZ) hl hk hv step
  | dataProp h hI e hκ Z hZ hl hk W hW step =>
    subst e
    obtain ⟨_, _, rfl, hls, _⟩ := hA.inst_inv_left
    exact .dataProp h (hI.levelEquiv hls) rfl hκ Z (hl _ _ _ hA hZ) hl hk W hW step

theorem ResFields.levelEquiv (hd : sig.Distinct) {k : Prop} {β : Type} {q : β → Nest Name}
    {a : ResumeAction β} (ha : a.Closed sig ι) {m : Name → Option β} :
    {ps : List Parameter} → {Γ : Scope} → {ν : Nesting β Γ} → {Θ Θ' : Telescope 0 Γ ps} →
      {θ θ' : Subst 0 [] Γ} → {ts ws : Terms 0 []} →
      ResFields sig ι k False q a m @ν Θ @θ ts ws → Telescope.LevelEquiv Θ Θ' →
      Subst.LevelEquiv θ θ' → ResFields sig ι k False q a m @ν Θ' @θ' ts ws
  | [], _, _, _, _, _, _, _, _, .nil, .nil, _ => .nil
  | _ :: _, _, _, _, _, _, _, _, _, .cons h he hs, .cons _ _ hA hΘ, hθ => by
    have hA' := hA.subst hθ
    refine .cons (fun _ => hA.nest m ▸ (h fun f => f.elim).congr hd ha hA' (fun _ => .rfl)
      fun _ => .rfl) (fun hp => he ((hA.nest m).trans hp)) fun b hb =>
        (hs b fun hp => ?_).levelEquiv hd ha hΘ (hθ.snoc (Term.LevelEquiv.refl b))
    exact (hb ((hA.nest m).symm.trans hp)).levelEquiv (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.refl _) hA'.symm

/-! ## Second Pass of a Map -/

/-- Each map of a codata type has its second pass: at each destructor, whatever the first pass
gives, the resumption into the corecursor of the map exists, at the grade `11ᵖ` of the map. -/
def Signature.SecondPasses (sig : Signature) : Prop :=
  ∀ {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {χ : Grade} {Ss : States 0 []} {gs : DestructorBranches 0 []}
    {νs : List (Nest Position)} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (_ : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) {as a : InstanceArgs 0 [] decl.scope}
    {t : Term 0 []} {ss : Terms 0 []} {Ss' : States 0 []} {gs' : DestructorBranches 0 []},
    Term.Resumed sig names r qs ls ps κ χ Ss gs (.inst νs) (.inst D qs₀ ls₀ ps₀ as) t
      (.corec Grade.one D qs₀ ls₀ ps₀ a ss Ss' gs') →
    ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length}, (T.body hI.inst).Pos d p q ς Ξ Θ B ψ →
      ∀ (θ : Subst 0 [] (Ξ.extend ps'.length)) (x : Term 0 []), ∃ w,
        Term.Resumed sig decl.names Grade.one qs₀ ls₀ ps₀ hI.sort
          (ψ.constant.getD .unrestrictedUnrestricted) Ss' gs' ((B.blockNest decl.names).map .corec)
          ((B.substLevels hI.levelSubst).subst θ) x w

/-- The second pass of each map exists, since the type of a map has no nested destructor: it takes
no step at a plain destructor, and resumes one position at a recursive one. -/
theorem Signature.secondPasses {sig : Signature} (hd : sig.Distinct) : sig.SecondPasses := by
  intro names r qs ls ps κ χ Ss gs νs decl D T h qs₀ ls₀ ps₀ hI as a t ss Ss' gs' hr
    d p q ς ps' Ξ Θ B ψ hpos θ x
  generalize hw : Term.corec Grade.one D qs₀ ls₀ ps₀ a ss Ss' gs' = w at hr
  generalize hA : Term.inst D qs₀ ls₀ ps₀ as = A at hr
  cases hr with
  | data => cases hw
  | codata h' _ _ hdir =>
    injection hA with _ _ hD
    subst hD
    obtain ⟨rfl, -⟩ := hd.hasCodataType_unique h' h
    rcases (hdir T h.2.1 h.2.2 hI.inst).pos hpos with hB | hB
    · rw [hB]
      exact ⟨x, .plain⟩
    · obtain ⟨-, _, _, _, _, _, rfl⟩ := Term.blockNest_direct_inv B hB
      rw [hB]
      exact ⟨_, .block trivial⟩

/-! ## Resumption at the Positions -/

/-- What the proof of a resumption asks of the positions: the nestings `g b` at which the reduction
resumes them, the types `S` that it reads there in place of those of the resumption, the types `E₁`
that the resumption reaches there, and its action `a`, which each resumption at `g b` of a type that
`S` reads as the second type of `E` gives. -/
structure ResumesPositions (sig : Signature) (ι : Interpretation) {β : Type}
    (E : β → Term 0 [] → Term 0 [] → Prop) (names : List Name) (r : Grade) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (κ : Universe 0) (Ss : States 0 [])
    (gs : DestructorBranches 0 []) (q : β → Nest Name) (g : β → Nest Position)
    (S : β → Term 0 [] → Term 0 [] → Prop) (E₁ : β → Term 0 [] → Prop) (a : ResumeAction β) :
    Prop where
  /-- A position that `q` leaves out has no resumption. -/
  idle : ∀ b, q b = .plain → g b = .plain
  /-- The types are read up to the values of their levels. -/
  levels : Term.RespectsLevels S
  /-- The action is closed under the terms that compute alike. -/
  closed : a.Closed sig ι
  /-- A resumption at a position is in the action. -/
  resume : ∀ b A A₂ A' χ x y, E₁ b A → E b A A₂ → Term.ReadsAs q g S (.direct b) A₂ A' →
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (g b) A' x y → a b A x y
  /-- Any two terms of a proposition are in the action. -/
  prop : ∀ b A, E₁ b A → (∃ n, A.IsTypeOfSort sig .prop n) → ∀ x y, a b A x y

variable (sig ι) in
/-- The property of the induction for two types: a term that the reduction resumes at a type read
in place of the second one, along the nestings `g`, is resumed at the first one. -/
abbrev ResumedMotive : PosMotive := fun {β} E ν A₁ A₂ =>
  ∀ {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {χ : Grade} {Ss : States 0 []} {gs : DestructorBranches 0 []}
    {q : β → Nest Name} {g : β → Nest Position} {S : β → Term 0 [] → Term 0 [] → Prop}
    {E₁ : β → Term 0 [] → Prop} {a : ResumeAction β} {A' t w : Term 0 []},
    ResumesPositions sig ι E names r qs ls ps κ Ss gs q g S E₁ a →
    Term.Placed sig ι q E₁ ν A₁ → Term.ReadsAs q g S ν A₂ A' →
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.bind g) A' t w →
      Res sig ι True q a ν A₁ t w

/-! ## Passes of a Map of a Codata Type -/

section

variable {β γ : Type} {k : Nat} {decl : TypeDeclaration} {Γ : Scope} {ns : List Name}
  {ds : Destructors k Γ ns} {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
  {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}

/-- The nesting of the result of a destructor in the first pass of a map. -/
theorem Destructors.Pos.nest_next (hpos : ds.Pos d p q ς Ξ Θ B ψ) (g : β → Nest Position)
    (νs : List (Nest β)) :
    (B.nest (Nest.marks decl.names .inr)
      (Nesting.liftN ps.length (hpos.nesting (innerNesting νs)))).bind
        (Sum.elim g fun _ => .direct (Position.next decl (Nest.bindList g νs))) =
      B.nest (Nest.marks decl.names fun _ => .next decl (Nest.bindList g νs))
        (Nesting.liftN ps.length (hpos.nesting (Nesting.ofArgs (Nest.bindList g νs)))) :=
  let f : β ⊕ Name → Nest Position :=
    Sum.elim g fun _ => .direct (Position.next decl (Nest.bindList g νs))
  Term.nest_bind f (Nest.marksBind_marks _ fun _ => rfl)
    (Nesting.liftN_bind f _ (hpos.nesting_bind f (innerNesting_bind f νs))) B

/-- The nesting of the result of a destructor in the second pass of a map. -/
theorem Destructors.Pos.nest_corec (hpos : ds.Pos d p q ς Ξ Θ B ψ) (νs : List (Nest β)) :
    (B.nest (Nest.marks decl.names .inr)
      (Nesting.liftN ps.length (hpos.nesting (innerNesting νs)))).bind
        (Sum.elim (fun _ => .plain) fun D => .direct (Position.corec D)) =
      (B.blockNest decl.names).map .corec := by
  let f : β ⊕ Name → Nest Position := Sum.elim (fun _ => .plain) fun D => .direct (Position.corec D)
  change Nest.bind f _ = _
  rw [Term.nest_bind f (m' := Nest.marks decl.names Position.corec) (ν' := Nesting.plain)
    (Nest.marksBind_marks _ fun _ => rfl) (Nesting.liftN_bind_plain _
      (hpos.nesting_bind_plain fun e x => ?_)) B]
  · exact ((Term.nest_map Position.corec (Nest.marks decl.names id) (ν := Nesting.plain)
      (ν' := Nesting.plain) (fun _ _ => rfl) B).trans
        (congrArg (fun m => B.nest m Nesting.plain) (Nest.marks_map _ _ _))).symm
  · rw [innerNesting_bind, Nesting.ofArgs_all_plain]
    exact Nest.bindList_plain νs

/-- The nesting of the result of a destructor whose positions a map leaves out. -/
theorem Destructors.Pos.nest_innerNesting_plain (hpos : ds.Pos d p q ς Ξ Θ B ψ)
    {g : β → Nest γ} {νs : List (Nest β)} (hν : (Nest.bindList g νs).all Nest.isPlain = true) :
    (B.nest (Nest.marks decl.names .inr)
      (Nesting.liftN ps.length (hpos.nesting (innerNesting νs)))).bind
        (Sum.elim g fun _ => .plain) = .plain := by
  refine Term.nest_bind_plain (fun D b hb => ?_) (Nesting.liftN_bind_plain _
    (hpos.nesting_bind_plain fun e x => ?_)) B
  · unfold Nest.marks at hb
    split at hb <;> cases hb
    rfl
  · rw [innerNesting_bind]
    exact Nesting.ofArgs_all_plain hν e x

end

/-- A new state of a map, resumed into the corecursor of the map, computes as this corecursor at the
state. -/
theorem Term.Alike.observed (hd : sig.Distinct) (hpre : sig.HasPrelude) {decl : TypeDeclaration}
    {D : Name} (hD : D ∈ decl.names) {qs : List Quality} {ls ls' : List (Level 0)}
    {ps : List Grade} (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type) {χ : Grade}
    {as a : InstanceArgs 0 [] decl.scope} {gs : DestructorBranches 0 []} {y x : Term 0 []}
    {κ₀ : Universe 0} {χ₀ : Grade} {S₀ : Telescope 0 [] [⟨Grade.one, Grade.one⟩]} {C₀ : Term 0 []}
    (hy : Term.Alike sig ι y
      (Term.position κ₀ Grade.one χ₀ S₀ [κ₀] (.cons (p := ⟨Grade.one, Grade.one⟩) x .nil) C₀)) :
    Term.Alike sig ι (Term.observed decl.names (some D) Grade.one qs ls ps (.inst D qs ls' ps a)
        (hI.mapStates as decl.names) gs hI.sort χ y)
      (.corec Grade.one D qs ls ps a (.cons x .nil) (hI.mapStates as decl.names) gs) := by
  have hst := hI.stateOf_mapStates as decl.names hD
  simp only [Term.observed, hst, InstanceArgs.varyingTerms_varyingParams,
    Telescope.instantiateTerms_terms]
  exact fun _ => Computesι.redStar_iff hd (RedStar.resume_next hpre
    ((hy _).2 (Whnf.ctor ..).computes).1 (.cons _ .nil) (Term.Packs.single _ _ _ _) hκ)

variable (sig ι) in
/-- The property of the induction for the fields of a constructor: the terms that the reduction
gives for those of the fields at the second substitution resume them at the first one. -/
abbrev ResumedFieldsMotive : PosFieldsMotive := fun {β} E m {_} ν {_} Θ θ₁ θ₂ =>
  ∀ {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {κ : Universe 0} {Ss : States 0 []} {gs : DestructorBranches 0 []}
    {q : β → Nest Name} {g : β → Nest Position} {S : β → Term 0 [] → Term 0 [] → Prop}
    {E₁ : β → Term 0 [] → Prop} {a : ResumeAction β} {ts ws : Terms 0 []},
    ResumesPositions sig ι E names r qs ls ps κ Ss gs q g S E₁ a →
    Telescope.Placed sig ι q E₁ m @ν Θ @θ₁ →
    Telescope.Resumes (sig.interpret ι) names r qs ls ps κ Ss gs E q g S E₁ a m @ν Θ @θ₂ ts ws →
      ResFields sig ι True False q a m @ν Θ @θ₁ ts ws

/-! ## Resumption along Two Types -/

theorem PosInduction.resumed (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) :
    PosInduction sig ι (fun {β} E ν A₁ A₂ =>
        (∀ b : β, ν = .direct b → E b A₁ A₂) ∧ ResumedMotive sig ι E ν A₁ A₂)
      (ResumedFieldsMotive sig ι) where
  plain {β E A₁ A₂} := by
    refine ⟨nofun, ?_⟩
    intro names r qs ls ps κ χ Ss gs q g S E₁ a A' t w _ _ _ hw
    cases hw
    exact .plain (.inr fun _ => .rfl)
  direct h := by
    refine ⟨fun | _, rfl => h, ?_⟩
    intro names r qs ls ps κ χ Ss gs q g S E₁ a A' t w hr hp hA hw
    cases hp with
    | direct hp => exact .direct (hr.resume _ _ _ _ _ _ _ hp h hA hw)
  codata {α E decl D T qs₀ l₁ l₂ ps₀ as₁ as₂ νs} h hI hls hdir P hP hPl hu hS := by
    refine ⟨nofun, ?_⟩
    intro names r qs ls ps κ χ Ss gs q g S E₁ a A' t w hr hp hA hw
    let g₁ : α ⊕ Name → Nest Position :=
      Sum.elim g fun _ => .direct (.next decl (Nest.bindList g νs))
    let g₂ : α ⊕ Name → Nest Position := Sum.elim (fun _ => .plain) fun D => .direct (.corec D)
    obtain ⟨-, hTm, rfl⟩ := id h
    have hDn := TypeDeclaration.codata_name_mem_names hTm
    have hz : ∀ T' ∈ decl.codataTypes, ∀ A B, P T'.name A B → T' = T := fun T' hT' A B hB => by
      obtain ⟨-, hT⟩ := hd.hasCodataType_unique ⟨h.1, hT', (hu _ _ _ hB).1⟩ h
      exact eq_of_heq hT
    cases hκ : hI.sort.quality with
    | prop =>
      exact hp.res hd hr.prop (fun e => nomatch e)
        ⟨_, hκ ▸ Term.IsTypeOfSort.inst h.1 hDn hI rfl⟩ t w
    | type =>
    cases hp with
    | data h' _ hA => exact (hd.inst_data_codata h' h hA.symm).elim
    | codata h' hI' hA' huq Y hY hl hi hk step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' hA'
    have hprop : ∀ {D' A}, Y D' A → D' ∈ decl.names →
        (∃ n, A.IsTypeOfSort sig .prop n) → False := by
      rintro D' A hY hD ⟨n, hn⟩
      obtain ⟨-, l, hIl, as', rfl, -⟩ := hi _ _ hY
      exact Term.IsTypeOfSort.inst_not_prop hd h.1 hD hIl hκ hn
    by_cases hν : (Nest.bindList g νs).all Nest.isPlain = true
    · -- No position is resumed: the term is kept.
      have hw : Term.Resumed _ _ _ _ _ _ _ _ _ _ (Nest.ofArgs (Nest.bindList g νs)) _ _ _ := hw
      rw [Nest.ofArgs, ite_eq_left hν] at hw
      cases hw
      let Z : ResumeAction Name := fun D' A x y =>
        Y D' A ∧ (D' ∈ decl.names → (∃ B, P D' A B) ∧ Term.Alike sig ι y x)
      have hZl : Z.Closed sig ι := fun D' A A' x x' y y' hA hx hy ⟨hY, h⟩ =>
        ⟨hl _ _ _ hA hY, fun hD =>
          have ⟨⟨B, hB⟩, hxy⟩ := h hD
          ⟨⟨B, hPl _ _ _ _ _ hB hA (.refl _)⟩, fun z => ((hy z).symm.trans (hxy z)).trans (hx z)⟩⟩
      refine .codata h hI rfl hκ Z ⟨hY, fun _ => ⟨⟨_, hP⟩, fun _ => .rfl⟩⟩ hZl
        (fun _ T' hT' l hI' as' x y hxy => hk T' hT' l hI' as' hxy.1)
        (fun T' hT' A x y v o hxy hx ho => ⟨v, o,
          ((hxy.2 (TypeDeclaration.codata_name_mem_names hT')).2 v).2 hx, ho⟩) ?_
      rintro T' hT' l hIl as' x y v v' o o' ⟨hY', hxy⟩ hx hy ho ho' f hf d p q' ς ps' Ξ Θ B ψ hpos
        ts₀ ts hts _
      obtain ⟨⟨B₀, hB₀⟩, hxy⟩ := hxy (TypeDeclaration.codata_name_mem_names hT')
      cases Computesι.det hd ((hxy _).2 hx) hy
      cases ho.unique ho'
      obtain rfl := hz T' hT' _ _ hB₀
      obtain ⟨-, _, bs₂, -, h₂⟩ := hu _ _ _ hB₀
      obtain ⟨l', a₂, rfl, -, -⟩ := h₂.symm.inst_inv_left
      have hb := hpos.nest_innerNesting_plain (decl := decl) hν
      have key : ResumedMotive sig ι (Sum.elim E P) _ _ _ := (hS l l' hIl as' a₂ hB₀ f o
        (fun hpos hp ts us hts => (hf _ _ _ _ _ _ _ _ _ hpos hp ts us hts).1) hpos ts₀ ts hts).2
      refine key
        (names := names) (r := r) (qs := qs) (ls := ls) (ps := ps) (κ := κ) (χ := χ) (Ss := Ss)
        (gs := gs) (q := innerBase q νs) (g := Sum.elim g fun _ => .plain)
        (S := Sum.elim S fun _ _ _ => True) (E₁ := Sum.elim E₁ Y) (a := Sum.elim a Z) ?_
        (step T' hT' l hIl as' hY' f o hf d p q' ς ps' Ξ Θ B ψ hpos ts₀ ts hts)
        (.of_plain (fun _ => .refl _) hb) (by rw [hb]; exact .plain)
      constructor
      · rintro (b | D')
        · exact hr.idle b
        · exact fun _ => rfl
      · rintro (b | D') A₁ A₂ A₁' A₂' h₁ h₂ h
        · exact hr.levels b _ _ _ _ h₁ h₂ h
        · trivial
      · rintro (b | D')
        · exact hr.closed b
        · exact hZl D'
      · rintro (b | D') A A₂ A' χ x y hE hP hA hw
        · exact hr.resume b A A₂ A' χ x y hE hP hA hw
        · cases hw
          exact ⟨hE, fun _ => ⟨⟨_, hP⟩, fun _ => .rfl⟩⟩
      · rintro (b | D') A hE hA x y
        · exact hr.prop b A hE hA x y
        · exact ⟨hE, fun hD => (hprop hE hD hA).elim⟩
    · have hν₀ : (Nest.inst νs).bind g ≠ .plain := fun h => hν (Nest.all_isPlain_of_ofArgs h)
      obtain ⟨_, _, _, _, ls', _, _, as', e, rfl, hls', has⟩ :=
        (show Term.ReadsAs q g S (.inst νs) _ _ from hA).2 hν₀
      cases e
      have hw : Term.Resumed _ _ _ _ _ _ _ _ _ _ (Nest.ofArgs (Nest.bindList g νs)) _ _ _ := hw
      rw [Nest.ofArgs, ite_eq_right hν] at hw
      obtain ⟨hI', Ss', gs', rfl, -, -, -, -, hm⟩ := hw.codata_map hd h hI.toAsMany
      have hqg : ∀ b, innerBase q νs b = .plain →
          g₁ b = .plain := by
        rintro (b | D') hb
        · exact hr.idle b hb
        · exact absurd (Nest.bindList_plain_of hr.idle νs (Nest.all_isPlain_of_ofArgs hb)) hν
      -- The states of the map, at arguments that agree with those of the second type.
      let Z : ResumeAction Name := fun D' A x y => Y D' A ∧ (D' ∈ decl.names →
        ∃ (l : List (Level 0)) (a₂ a' : InstanceArgs 0 [] decl.scope) (x₀ : Term 0 []),
          P D' A (.inst D' qs₀ l ps₀ a₂) ∧
          (∀ (e : Scope.Entry) (y : Var decl.scope e),
            Nesting.ofArgs (Nest.bindList q νs) y = .plain →
              Term.LevelEquiv (a₂.toSubst y) (a'.toSubst y)) ∧
          Term.Alike sig ι x x₀ ∧
          Term.Alike sig ι y (.corec Grade.one D' qs₀ ls' ps₀ a' (.cons x₀ .nil) Ss' gs'))
      have hZl : Z.Closed sig ι := fun D' A A' x x' y y' hA hx hy ⟨hY, h⟩ =>
        ⟨hl _ _ _ hA hY, fun hD =>
          have ⟨l, a₂, a', x₀, hB, ha, hx₀, hy₀⟩ := h hD
          ⟨l, a₂, a', x₀, hPl _ _ _ _ _ hB hA (.refl _), ha,
            fun z => (hx z).symm.trans (hx₀ z), fun z => (hy z).symm.trans (hy₀ z)⟩⟩
      refine .codata h hI rfl hκ Z ⟨hY, fun _ => ⟨_, _, _, _, hP, fun e y hy => ?_,
          fun _ => .rfl, fun _ => .rfl⟩⟩ hZl
        (fun _ T' hT' l hI' as' x y hxy => hk T' hT' l hI' as' hxy.1)
        (fun T' hT' A x y v o hxy hx ho =>
          have ⟨_, _, _, _, _, _, _, hy₀⟩ :=
            hxy.2 (TypeDeclaration.codata_name_mem_names hT')
          ⟨_, _, (hy₀ _).2 (Whnf.corec ..).computes, _, _, _, _, _, _, _, _, _, rfl, rfl⟩) ?_
      · have hq' := (Nesting.ofArgs_bind q νs e y).trans hy
        have hg' := (Nesting.ofArgs_bind g νs e y).symm.trans (Nest.bind_plain_of hr.idle _ hq')
        rw [InstanceArgs.toSubst_targetIn Ss _ as' y hg']
        exact (InstanceArgs.ReadsAs.toSubst νs as₂ as' has e y).levelEquiv_of_plain hq'
      rintro T' hT' l hIl as₁' x y v v' o o' ⟨hY', hxy⟩ hx hy ho ho' f hf d p q' ς ps' Ξ Θ B ψ hpos
        ts₀ ts hts hpr
      obtain ⟨l', a₂, a', x₀, hB₀, ha, hx₀, hy₀⟩ :=
        hxy (TypeDeclaration.codata_name_mem_names hT')
      cases Computesι.det hd ((hy₀ _).1 hy) (Whnf.corec ..).computes
      cases ho'.unique ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
      obtain rfl := hz T' hT' _ _ hB₀
      have hL : Level.ListEquiv l ls' := by
        obtain ⟨-, _, _, h₁, -⟩ := hu _ _ _ hB₀
        cases h₁ with
        | inst _ _ _ hl₁ _ => exact hl₁.trans (hls.trans hls')
      have hun : ∀ (e : Scope.Entry) (y : Var decl.scope e), y.level < decl.uniformScope.length →
          Term.LevelEquiv (a₂.toSubst y) (as₂.toSubst y) := by
        obtain ⟨-, _, _, -, h₂⟩ := hu _ _ _ hB₀
        cases h₂ with
        | inst _ _ _ _ h₂ => exact fun _ y hy => (h₂.symm.toSubst_of_uniform y hy).symm
      let as'' := (as'.uniform decl.varying).withVarying (a'.varying decl.varying)
      let c := Term.corec Grade.one T'.name qs₀ ls' ps₀ a' (.cons x₀ .nil) Ss' gs'
      have hob : ∀ (b : InstanceArgs 0 [] decl.scope) {d : Name} {p q ς : Grade}
          {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope 0 Ξ ps'}
          {B : Term 0 (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
          (hpos : ((T'.body hI.inst).substLevels hIl.levelSubst).Pos d p q ς Ξ Θ B ψ),
          hpos.sort.quality = .type → ∀ us : Args 0 [] ps',
          Term.Alike sig ι ((x₀.observation T'.name qs₀ ls' ps₀ b d ps').subst us.toSubst)
            ((o d ps').subst us.toSubst) := by
        intro b d p q ς ps' Ξ Θ B ψ hpos hq us
        rcases ObsEquiv.of_computes (s := .type) hd h hI.toAsMany hIl.levelSubst (D := T'.name)
          (ls := ls') (as := b) ((hx₀ v).1 hx) ho with h | h
        · cases h
        · exact h hpos hq us.toSubst
      -- The two passes of the map at a destructor.
      have hps : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length} (hpos : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ)
          (us : Args 0 [] ps'), hpos.sort.quality = .type → ∃ u w χ₁,
          Term.Resumed (sig.interpret ι) names r qs ls ps κ χ₁ Ss gs
            ((B.nest (Nest.marks decl.names .inr)
              (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs)))).bind g₁)
            ((B.substLevels hI'.levelSubst).subst (Subst.append (hpos.obsSubst
              (x₀.observation T'.name qs₀ ls' ps₀ as'') as''.toSubst) us.toSubst))
            ((x₀.observation T'.name qs₀ ls' ps₀ (((InstanceArgs.positionsIn names κ r Ss
              (Nest.sources (Nest.bindList g νs)) as').uniform decl.varying).withVarying
                (a'.varying decl.varying)) d ps').subst us.toSubst) u ∧
          Term.Resumed (sig.interpret ι) decl.names Grade.one qs₀ ls' ps₀ hI'.sort
            (ψ.constant.getD .unrestrictedUnrestricted) Ss' gs'
            ((B.nest (Nest.marks decl.names .inr)
              (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs)))).bind g₂)
            ((B.substLevels hI'.levelSubst).subst (Subst.append (hpos.obsSubst
              (c.observation T'.name qs₀ ls' ps₀ a') a'.toSubst) us.toSubst)) u w ∧
          Term.Alike sig ι ((c.observation T'.name qs₀ ls' ps₀ a' d ps').subst us.toSubst) w := by
        intro d p q ς ps' Ξ Θ B ψ hpos us hq
        obtain ⟨u, χ₁, -, hr₁, hr₂⟩ := hm.passes hpos a' x₀
        have hr₁ := hr₁.subst us.toSubst
        rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
          Term.subst_append] at hr₁
        obtain ⟨w, hw₂⟩ := hU h.interpret hI' hw hpos (Subst.append (hpos.obsSubstOf T'.name qs₀
          ls' ps₀ a' c) us.toSubst) (u.subst us.toSubst)
        refine ⟨u.subst us.toSubst, w, χ₁, ?_, ?_, hr₂ hq us w hw₂⟩
        · rw [hpos.nest_next]
          exact hr₁
        · rw [hpos.nest_corec]
          exact hw₂
      -- The observations at which the types of the two passes are read.
      have hfo : ∀ o' : Observations, (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter}
          {Ξ : Scope} {Θ : Telescope 0 Ξ ps'} {B : Term 0 (Ξ.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length}
          (hpos : ((T'.body hI.inst).substLevels hIl.levelSubst).Pos d p q ς Ξ Θ B ψ),
          hpos.sort.quality = .type → B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain →
          ∀ us : Args 0 [] ps', Term.Alike sig ι ((o' d ps').subst us.toSubst)
            ((o d ps').subst us.toSubst)) →
          ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter}
          {Ξ : Scope} {Θ : Telescope 0 Ξ ps'} {B : Term 0 (Ξ.extend ps'.length)}
          {ψ : ResultOwnership Grade ps'.length}
          (hpos : ((T'.body hI.inst).substLevels hIl.levelSubst).Pos d p q ς Ξ Θ B ψ),
          B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain →
          ∀ ts us : Args 0 [] ps',
          EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f as₁'.toSubst)))
            ts.toSubst us.toSubst →
          ValidEqTerm₀ sig ι ((f d ps').subst ts.toSubst) ((o' d ps').subst us.toSubst)
            (B.subst (Subst.append (hpos.obsSubst f as₁'.toSubst) ts.toSubst)) := by
        intro o' ho' d p q ς ps' Ξ Θ B ψ hpos hB ts us hts
        obtain ⟨h₁, h₂⟩ := hf _ _ _ _ _ _ _ _ _ hpos hB ts us hts
        refine h₁.resumed_right hd ?_
        cases hq : hpos.sort.quality with
        | prop => exact .inl (h₂ hq)
        | type => exact .inr (ho' hpos hq hB us)
      have hf₁ := @hfo (x₀.observation T'.name qs₀ ls' ps₀ as'') fun hpos hq _ us =>
        hob as'' hpos hq us
      have hf₂ := @hfo (c.observation T'.name qs₀ ls' ps₀ a') (by
        intro d p q ς ps' Ξ Θ B ψ hpos
        refine Destructors.Pos.substLevels_rec hIl.levelSubst (T'.body hI.inst) ?_ Ξ Θ B ψ hpos
        intro Ξ Θ B ψ hpos hq hB us
        obtain ⟨u, w, χ₁, hr₁, hr₂, hw⟩ := hps hpos us
          ((congrArg Universe.quality (hpos.sort_substLevels hIl.levelSubst)).symm.trans hq)
        rw [hpos.nesting_substLevels, Term.nest_substLevels] at hB
        rw [hB] at hr₁ hr₂
        cases hr₁
        cases hr₂
        exact fun z => (hw z).trans (hob _ (hpos.substLevels _) hq us z))
      have hZp : ∀ b A, Sum.elim E₁ Y b A → (∃ n, A.IsTypeOfSort sig .prop n) → ∀ x y,
          Sum.elim a Z b A x y := by
        rintro (b | D') A hE hA x y
        · exact hr.prop b A hE hA x y
        · exact ⟨hE, fun hD => (hprop hE hD hA).elim⟩
      have hpl := step T' hTm l hIl as₁' hY' f o hf d p q' ς ps' Ξ Θ B ψ hpos ts₀ ts hts
      cases hq : hpos.sort.quality with
      | prop =>
        by_cases hB : B.nest (Nest.marks decl.names .inr)
            (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) = .plain
        · rw [hB]
          exact .plain (.inl ((hf _ _ _ _ _ _ _ _ _ hpos hB ts₀ ts hts).2 hq))
        · exact hpl.res hd hZp hB (hpr hq hB) _ _
      | type =>
      let S₁ : α ⊕ Name → Term 0 [] → Term 0 [] → Prop := Sum.elim S fun _ _ _ => True
      let S₂ : α ⊕ Name → Term 0 [] → Term 0 [] → Prop := Sum.elim S fun D' A A' =>
        ∃ (Δ : Scope) (qs : List Quality) (ls ls' : List (Level 0)) (ps : List Grade)
          (b b' : InstanceArgs 0 [] Δ), A = .inst D' qs ls ps b ∧ A' = .inst D' qs ls' ps b' ∧
          ∀ (e : Scope.Entry) (y : Var Δ e), Nesting.ofArgs (Nest.bindList q νs) y = .plain →
            Term.LevelEquiv (b.toSubst y) (b'.toSubst y)
      have hS₁ : Term.RespectsLevels S₁ := by
        rintro (b | D') A₁ A₂ A₁' A₂' h₁ h₂ h
        · exact hr.levels b _ _ _ _ h₁ h₂ h
        · trivial
      have hS₂ : Term.RespectsLevels S₂ := by
        rintro (b | D') A₁ A₂ A₁' A₂' h₁ h₂ h
        · exact hr.levels b _ _ _ _ h₁ h₂ h
        · obtain ⟨Δ, qs, ls, ls', ps, b, b', rfl, rfl, h⟩ := h
          obtain ⟨_, _, rfl, -, h₁⟩ := h₁.inst_inv_left
          obtain ⟨_, _, rfl, -, h₂⟩ := h₂.inst_inv_left
          exact ⟨_, _, _, _, _, _, _, rfl, rfl, fun e y hy =>
            ((h₁.toSubst y).symm.trans (h e y hy)).trans (h₂.toSubst y)⟩
      have hm₁ : Term.MarksReadAs (innerBase q νs) g₁ S₁ (Nest.marks decl.names .inr) := by
        intro D' b hb _ Δ qs ls ls' ps b₁ b₂ μs _ _ _
        unfold Nest.marks at hb
        split at hb <;> cases hb
        trivial
      have hm₂ : Term.MarksReadAs (innerBase q νs) g₂ S₂ (Nest.marks decl.names .inr) := by
        intro D' b hb _ Δ qs ls ls' ps b₁ b₂ μs _ hμ h
        unfold Nest.marks at hb
        split at hb <;> cases hb
        exact ⟨_, _, _, _, _, _, _, rfl, rfl, fun e y hy =>
          h e y (Nesting.ofArgs_plain_of_ofArgs hμ.symm hy)⟩
      have hθ₁ : Subst.ReadsAs (innerBase q νs) g₁ S₁ (innerNesting νs) a₂.toSubst
          as''.toSubst := fun e x => Term.ReadsAs.map Sum.inl _
        (InstanceArgs.ReadsAs.withVarying hr.levels hr.idle huq has hun ha e x)
      have hθ₂ : Subst.ReadsAs (innerBase q νs) g₂ S₂ (innerNesting νs) a₂.toSubst
          a'.toSubst := fun e x => by
        refine .of_plain (fun hx => ha e x ((innerNesting_bind _ νs e x).symm.trans hx)) ?_
        rw [innerNesting_bind]
        exact Nesting.ofArgs_all_plain (Nest.bindList_plain νs) e x
      -- The first pass gives new states of the map, and the second one the map at these states.
      let next : ResumeAction Name := fun D' _ x y => D' ∈ decl.names →
        ∃ (κ₀ : Universe 0) (χ₀ : Grade) (S₀ : Telescope 0 [] [⟨Grade.one, Grade.one⟩])
          (C₀ : Term 0 []) (x₁ : Term 0 []), Term.Alike sig ι x x₁ ∧
          Term.Alike sig ι y (.position κ₀ Grade.one χ₀ S₀ [κ₀] (.cons x₁ .nil) C₀)
      have hr₁ : ResumesPositions sig ι (Sum.elim E P) names r qs ls ps κ Ss gs (innerBase q νs)
          g₁ S₁ (Sum.elim E₁ Y) (Sum.elim a next) := by
        refine ⟨hqg, hS₁, ?_, ?_, ?_⟩
        · rintro (b | D') A A' x x' y y' hA hx hy h
          · exact hr.closed b _ _ _ _ _ _ hA hx hy h
          · exact fun hD =>
              have ⟨κ₀, χ₀, S₀, C₀, x₁, h₁, h₂⟩ := h hD
              ⟨κ₀, χ₀, S₀, C₀, x₁, fun z => (hx z).symm.trans (h₁ z),
                fun z => (hy z).symm.trans (h₂ z)⟩
        · rintro (b | D') A A₂ A' χ x y hE hP hA hw
          · exact hr.resume b A A₂ A' χ x y hE hP hA hw
          · cases hw
            exact fun _ => ⟨_, _, _, _, _, fun _ => .rfl, fun _ => .rfl⟩
        · rintro (b | D') A hE hA x y
          · exact hr.prop b A hE hA x y
          · exact fun hD => (hprop hE hD hA).elim
      have hr₂ : ResumesPositions sig ι (Sum.elim E P) decl.names Grade.one qs₀ ls' ps₀ hI'.sort
          Ss' gs' (innerBase q νs) g₂ S₂ (Sum.elim E₁ Y)
          (fun b A y z => ∀ x, Sum.elim a next b A x y → Sum.elim a Z b A x z) := by
        refine ⟨?_, hS₂, ?_, ?_, ?_⟩
        · rintro (b | D') hb
          · rfl
          · exact nomatch hqg (.inr D') hb
        · intro b A A' y y' z z' hA hy hz h x hx
          have h₁ : Sum.elim a next b A x y :=
            hr₁.closed b _ _ _ _ _ _ hA.symm (fun _ => .rfl) (fun v => (hy v).symm) hx
          have h₂ := h x h₁
          rcases b with b | D'
          · exact hr.closed b _ _ _ _ _ _ hA (fun _ => .rfl) hz h₂
          · exact hZl D' _ _ _ _ _ _ hA (fun _ => .rfl) hz h₂
        · rintro (b | D') A A₂ A' χ y z hE hP hA hw x hn
          · cases hw
            exact hn
          · refine ⟨hE, fun hD => ?_⟩
            obtain ⟨κ₀, χ₀, S₀, C₀, x₁, hx₁, hy₁⟩ := hn hD
            obtain ⟨rfl, _, _, -, h₂⟩ := hu _ _ _ hP
            obtain ⟨l₃, a₃, rfl, -, -⟩ := h₂.symm.inst_inv_left
            have hs := hA.2 (fun h => nomatch h) (fun x => Var.eta x)
            rw [Term.subst_id_of (fun _ => rfl), Term.subst_id_of (fun _ => rfl)] at hs
            obtain ⟨_, _, _, _, _, _, a₄, e, rfl, hag⟩ := hs
            cases e
            cases hw
            refine ⟨l₃, a₃, a₄, x₁, hP, hag, hx₁, ?_⟩
            rw [hm.states]
            exact Term.Alike.observed hd hpre hD hI' hκ hy₁
        · exact fun b A hE hA y z x _ => hZp b A hE hA x z
      have hD := (hk T' hTm l hIl as₁' hY').1
      revert hts hpl hq
      clear hpr
      refine Destructors.Pos.substLevels_rec hIl.levelSubst (T'.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos hts hpl hq
      obtain ⟨u, w, χ₁, hw₁, hw₂, hw⟩ := hps hpos ts
        ((congrArg Universe.quality (hpos.sort_substLevels hIl.levelSubst)).symm.trans hq)
      have hn : (B.substLevels hIl.levelSubst).nest (Nest.marks decl.names .inr)
          (Nesting.liftN ps'.length ((hpos.substLevels hIl.levelSubst).nesting (innerNesting νs)))
            = B.nest (Nest.marks decl.names .inr)
              (Nesting.liftN ps'.length (hpos.nesting (innerNesting νs))) := by
        rw [hpos.nesting_substLevels, Term.nest_substLevels]
      have hB := (Term.substLevels_levelEquiv (hL.getFin hIl.levels hI'.levels) B)
      have key₁ : ResumedMotive sig ι (Sum.elim E P) _ _ _ := (hS l l' hIl as₁' a₂ hB₀ f _ hf₁
        (hpos.substLevels hIl.levelSubst) ts₀ ts hts).2
      have key₂ : ResumedMotive sig ι (Sum.elim E P) _ _ _ := (hS l l' hIl as₁' a₂ hB₀ f _ hf₂
        (hpos.substLevels hIl.levelSubst) ts₀ ts hts).2
      have pass₁ := key₁ hr₁ hpl ((hD.readsAs hS₁ hm₁ (innerNesting_bind _ νs)
        (hpos.substLevels hIl.levelSubst) hθ₁ _ ts).congr hS₁ (.refl _) (by
          rw [hpos.obsSubst_posSubstLevels_eq]
          exact hB.subst (Subst.LevelEquiv.refl _))) (by rw [hn]; exact hw₁)
      have pass₂ := key₂ hr₂ hpl ((hD.readsAs hS₂ hm₂ (innerNesting_bind _ νs)
        (hpos.substLevels hIl.levelSubst) hθ₂ _ ts).congr hS₂ (.refl _) (by
          rw [hpos.obsSubst_posSubstLevels_eq]
          exact hB.subst (Subst.LevelEquiv.refl _))) (by rw [hn]; exact hw₂)
      exact (pass₁.comp hd (fun b A x y z h h' => h' x h) pass₂).congr hd (by
        rintro (b | D')
        · exact hr.closed b
        · exact hZl D') (.refl _) (hob _ (hpos.substLevels hIl.levelSubst) hq ts)
        fun z => (hw z).symm
  data {α E decl D T qs₀ l₁ l₂ ps₀ as₁ as₂ νs} h hI hls hdir c₁ c₂ hctx hc hS := by
    refine ⟨nofun, ?_⟩
    intro names r qs ls ps κ χ Ss gs q g S E₁ a A' t w hr hp hA hw
    obtain ⟨-, hTm, rfl⟩ := id h
    have hDn := TypeDeclaration.name_mem_names hTm
    let σ := fun x => (hI.levelSubst x).closedValue
    cases hκ : hI.sort.quality with
    | prop =>
      exact hp.res hd hr.prop (fun e => nomatch e)
        ⟨_, hκ ▸ Term.IsTypeOfSort.inst h.1 hDn hI rfl⟩ t w
    | type =>
    cases hp with
    | codata h' _ hA => exact (hd.inst_data_codata h h' hA).elim
    | data h' hI' hA' huq Y hY hl hi hk step =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hA'
    have hprop : ∀ {D' A}, Y D' A → D' ∈ decl.names →
        (∃ n, A.IsTypeOfSort sig .prop n) → False := by
      rintro D' A hY hD ⟨n, hn⟩
      obtain ⟨l, hIl, as', rfl, -⟩ := hi _ _ hY
      exact Term.IsTypeOfSort.inst_not_prop hd h.1 hD hIl hκ hn
    have hL : Level.ListEquiv (List.ofFn fun i => Level.ofNat (σ i)) l₁ :=
      Level.ListEquiv.of_getFin (by simp) hI.levels fun i => by
        rw [List.getFin_ofFn]
        exact Level.ofNat_closedValue _
    let hI₀ : decl.AsMany qs₀ (List.ofFn fun i => Level.ofNat (σ i)) ps₀ := hI.levelEquiv hL.symm
    have hLs : hI₀.levelSubst = fun i => Level.ofNat (σ i) := List.getFin_ofFn _ _
    -- The fields at the terms that the reduction gives.
    have hfields : ∀ {g' : α ⊕ Name → Nest Position}
        {S' : α ⊕ Name → Term 0 [] → Term 0 [] → Prop} {Z : ResumeAction Name},
        ResumesPositions sig ι (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany σ as₁ as₂ c₁ c₂))
          names r qs ls ps κ Ss gs (innerBase q νs) g' S' (Sum.elim E₁ Y) (Sum.elim a Z) →
        ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels σ)
          ((c₁.uniform decl.varying).withVarying bs₁).toSubst
          ((c₂.uniform decl.varying).withVarying bs₂).toSubst →
        ∀ (l : List (Level 0)) (hIl : decl.AsMany qs₀ l ps₀) (as : InstanceArgs 0 [] decl.scope),
        Term.LevelEquiv (.inst T'.name qs₀ l ps₀ as)
          (.inst T'.name qs₀ l₁ ps₀ ((as₁.uniform decl.varying).withVarying bs₁)) →
        Y T'.name (.inst T'.name qs₀ l ps₀ as) → ∀ ts ws : Terms 0 [],
        Telescope.Resumes (sig.interpret ι) names r qs ls ps κ Ss gs (Sum.elim E
            (decl.EqualInstances sig ι hI.toAsMany σ as₁ as₂ c₁ c₂)) (innerBase q νs) g' S'
          (Sum.elim E₁ Y) (Sum.elim a Z) (Nest.marks decl.names .inr) (innerNesting νs)
          ((c.fields hI.inst).atLevels σ)
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst ts ws →
        ResFields sig ι True False (innerBase q νs) (Sum.elim a Z) (Nest.marks decl.names .inr)
          (innerNesting νs) ((c.fields hI.inst).substLevels hIl.levelSubst) as.toSubst ts ws := by
      intro g' S' Z hr' T' hT' c hc bs₁ bs₂ hbs l hIl as has hY' ts ws hw
      cases has with
      | inst _ _ _ hl' has =>
      have hp := step T' hT' c hc _ hI₀ ((as₁.uniform decl.varying).withVarying bs₁)
        (hl _ _ _ (.inst _ _ _ (hl'.trans hL.symm) has) hY')
      rw [hLs] at hp
      exact (hS T' hT' c hc bs₁ bs₂ hbs hr' hp hw).levelEquiv hd hr'.closed
        (Telescope.substLevels_levelEquiv (fun i => (congrFun hLs i) ▸
          (hL.trans hl'.symm).getFin hI₀.levels hIl.levels i) _) has.symm.toSubst
    have hEq : ∀ {D' A B}, decl.EqualInstances sig ι hI.toAsMany σ as₁ as₂ c₁ c₂ D' A B →
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels σ)
            ((c₁.uniform decl.varying).withVarying bs₁).toSubst
            ((c₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv A
            (.inst D' qs₀ l₁ ps₀ ((as₁.uniform decl.varying).withVarying bs₁)) ∧
          Term.LevelEquiv B
            (.inst D' qs₀ l₁ ps₀ ((as₂.uniform decl.varying).withVarying bs₂)) := by
      rintro D' A B ⟨bs₁, bs₂, hb, h₁, h₂⟩
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at h₁ h₂
      exact ⟨bs₁, bs₂, hb, h₁.trans (.inst _ _ _ hL (.refl _)),
        h₂.trans (.inst _ _ _ hL (.refl _))⟩
    by_cases hν : (Nest.bindList g νs).all Nest.isPlain = true
    · -- No position is resumed: the term is kept.
      have hw : Term.Resumed _ _ _ _ _ _ _ _ _ _ (Nest.ofArgs (Nest.bindList g νs)) _ _ _ := hw
      rw [Nest.ofArgs, ite_eq_left hν] at hw
      cases hw
      let Z : ResumeAction Name := fun D' A x y => Y D' A ∧ (D' ∈ decl.names →
        (∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels σ)
            ((c₁.uniform decl.varying).withVarying bs₁).toSubst
            ((c₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv A
            (.inst D' qs₀ l₁ ps₀ ((as₁.uniform decl.varying).withVarying bs₁))) ∧
        Term.Alike sig ι y x)
      have hZl : Z.Closed sig ι := fun D' A A' x x' y y' hA hx hy ⟨hY, h⟩ =>
        ⟨hl _ _ _ hA hY, fun hD =>
          have ⟨⟨bs₁, bs₂, hb, h₁⟩, hxy⟩ := h hD
          ⟨⟨bs₁, bs₂, hb, hA.symm.trans h₁⟩, fun z => ((hy z).symm.trans (hxy z)).trans (hx z)⟩⟩
      have hr' : ResumesPositions sig ι (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany σ
          as₁ as₂ c₁ c₂)) names r qs ls ps κ Ss gs (innerBase q νs) (Sum.elim g fun _ => .plain)
          (Sum.elim S fun _ _ _ => True) (Sum.elim E₁ Y) (Sum.elim a Z) := by
        constructor
        · rintro (b | D')
          · exact hr.idle b
          · exact fun _ => rfl
        · rintro (b | D') A₁ A₂ A₁' A₂' h₁ h₂ h
          · exact hr.levels b _ _ _ _ h₁ h₂ h
          · trivial
        · rintro (b | D')
          · exact hr.closed b
          · exact hZl D'
        · rintro (b | D') A A₂ A' χ x y hE hP hA hw
          · exact hr.resume b A A₂ A' χ x y hE hP hA hw
          · cases hw
            obtain ⟨bs₁, bs₂, hb, h₁, -⟩ := hEq hP
            exact ⟨hE, fun _ => ⟨⟨bs₁, bs₂, hb, h₁⟩, fun _ => .rfl⟩⟩
        · rintro (b | D') A hE hA x y
          · exact hr.prop b A hE hA x y
          · exact ⟨hE, fun hD => (hprop hE hD hA).elim⟩
      refine .data h hI rfl hκ Z ⟨hY, fun _ => ⟨⟨as₁.varying decl.varying, as₂.varying decl.varying,
          hc, by rw [InstanceArgs.withVarying_split]; exact .refl _⟩, fun _ => .rfl⟩⟩ hZl
        (fun _ T' hT' l hI' as' x y hxy => hk T' hT' l hI' as' hxy.1)
        (fun T' hT' c hc l _ as' x y v ts hxy hx hv hn => ⟨v, ts,
          ((hxy.2 (TypeDeclaration.name_mem_names hT')).2 v).2 hx, hv, rfl⟩) ?_
      intro T' hT' c hc l hIl as' x y v v' ts ws hxy hx hy hv hv' hn
      obtain ⟨⟨bs₁, bs₂, hb, h₁⟩, hxy'⟩ := hxy.2 (TypeDeclaration.name_mem_names hT')
      cases Computesι.det hd ((hxy' _).2 hx) hy
      obtain ⟨-, -, rfl⟩ := hv.inj hv'
      refine hfields hr' T' hT' c hc bs₁ bs₂ hb l hIl as' h₁ hxy.1 ts ts
        (Telescope.resumes_refl (Nest.marks_bind_plain fun _ => rfl) _ (fun e x => ?_) ts hn)
      rw [innerNesting_bind]
      exact Nesting.ofArgs_all_plain hν e x
    · have hν₀ : (Nest.inst νs).bind g ≠ .plain := fun h => hν (Nest.all_isPlain_of_ofArgs h)
      obtain ⟨_, _, _, _, ls', _, _, as', e, rfl, hls', has⟩ :=
        (show Term.ReadsAs q g S (.inst νs) _ _ from hA).2 hν₀
      cases e
      have hw : Term.Resumed _ _ _ _ _ _ _ _ _ _ (Nest.ofArgs (Nest.bindList g νs)) _ _ _ := hw
      rw [Nest.ofArgs, ite_eq_right hν] at hw
      let hI₂ : decl.AsMany qs₀ ls' ps₀ := hI.levelEquiv (hls.trans hls')
      obtain ⟨Cs, us, rfl, -, -, hus, hut⟩ := hw.inst_data_map hd.interpret h.interpret hI₂
      -- No field is resumed at a type of the block: its recursive result is.
      let g' : α ⊕ Name → Nest Position := Sum.elim g fun D => .direct (.corec D)
      let S' : α ⊕ Name → Term 0 [] → Term 0 [] → Prop := Sum.elim S fun _ _ _ => False
      let P := InstanceArgs.positionsIn names κ r Ss (Nest.sources (Nest.bindList g νs)) as'
      have hS' : Term.RespectsLevels S' := by
        rintro (b | D') A₁ A₂ A₁' A₂' h₁ h₂ h
        · exact hr.levels b _ _ _ _ h₁ h₂ h
        · exact h
      -- The second instance and the one of the recursor agree at the parameters without position.
      have hP : ∀ (e : Scope.Entry) (y : Var decl.scope e),
          Nesting.ofArgs (Nest.bindList q νs) y = .plain →
            Term.LevelEquiv (as₂.toSubst y) (P.toSubst y) := fun e y hy => by
        have hq' := (Nesting.ofArgs_bind q νs e y).trans hy
        rw [InstanceArgs.toSubst_positionsIn Ss _ as' y (by
          rw [Nest.sources_bindList, ← Nesting.ofArgs_bind]
          exact Nest.bind_plain_of (fun b hb => Nest.source_eq_plain.2 (hr.idle b hb)) _ hq')]
        exact (InstanceArgs.ReadsAs.toSubst νs as₂ as' has e y).levelEquiv_of_plain hq'
      let Z : ResumeAction Name := fun D' A x y => Y D' A ∧ (D' ∈ decl.names →
        ∃ (bs₁ bs₂ cs : Args 0 [] decl.varyingParams) (x₀ : Term 0 []),
          EqSubst sig ι ((decl.params hI.inst).atLevels σ)
            ((c₁.uniform decl.varying).withVarying bs₁).toSubst
            ((c₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv A
            (.inst D' qs₀ l₁ ps₀ ((as₁.uniform decl.varying).withVarying bs₁)) ∧
          Args.LevelEquiv bs₂ cs ∧ Term.Alike sig ι x x₀ ∧
          Term.Alike sig ι y (.recursor Grade.one Grade.one Grade.one D' qs₀ ls' ps₀
            ((P.uniform decl.varying).withVarying cs) x₀ hI₂.sort Cs us))
      have hZl : Z.Closed sig ι := fun D' A A' x x' y y' hA hx hy ⟨hY, h⟩ =>
        ⟨hl _ _ _ hA hY, fun hD =>
          have ⟨bs₁, bs₂, cs, x₀, hb, h₁, hcs, hx₀, hy₀⟩ := h hD
          ⟨bs₁, bs₂, cs, x₀, hb, hA.symm.trans h₁, hcs,
            fun z => (hx z).symm.trans (hx₀ z), fun z => (hy z).symm.trans (hy₀ z)⟩⟩
      have hr' : ResumesPositions sig ι (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany σ
          as₁ as₂ c₁ c₂)) names r qs ls ps κ Ss gs (innerBase q νs) g' S' (Sum.elim E₁ Y)
          (Sum.elim a Z) := by
        refine ⟨?_, hS', ?_, ?_, ?_⟩
        · rintro (b | D') hb
          · exact hr.idle b hb
          · exact absurd (Nest.bindList_plain_of hr.idle νs (Nest.all_isPlain_of_ofArgs hb)) hν
        · rintro (b | D')
          · exact hr.closed b
          · exact hZl D'
        · rintro (b | D') A A₂ A' χ x y hE hP hA hw
          · exact hr.resume b A A₂ A' χ x y hE hP hA hw
          · exact (hA.2 (fun h => nomatch h) (fun x => Var.eta x)).elim
        · rintro (b | D') A hE hA x y
          · exact hr.prop b A hE hA x y
          · exact ⟨hE, fun hD => (hprop hE hD hA).elim⟩
      -- The recursor computes on a constructor, whose fields it resumes.
      have hred : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (x₀ v : Term 0 [])
          (cs : Args 0 [] decl.varyingParams) (ts : Args 0 [] (c.params hI.inst)),
          Computesι sig ι x₀ v → v.IsCtor T'.name c.name ts.terms →
          ∃ (rs : Args 0 [] (c.nestResultParams hI.inst decl.names)) (v' : Term 0 [])
            (ws : Terms 0 []),
            Constructor.ResultTerms (sig.interpret ι) ⟨hI₂.sort.quality, Grade.one, Grade.one⟩ c
              hI.inst decl.names hI₂.levelSubst ((P.uniform decl.varying).withVarying cs)
              (Lifting.ofMotives decl.names qs₀ ls' ps₀
                (hI₂.varyingTelescope ((P.uniform decl.varying).withVarying cs))
                ((P.uniform decl.varying).withVarying cs) hI₂.sort.level Grade.one Cs)
              (Term.recursorAt Grade.one Grade.one Grade.one qs₀ ls' ps₀
                ((P.uniform decl.varying).withVarying cs) hI₂.sort Cs us) ts rs ∧
            Computesι sig ι (.recursor Grade.one Grade.one Grade.one T'.name qs₀ ls' ps₀
              ((P.uniform decl.varying).withVarying cs) x₀ hI₂.sort Cs us) v' ∧
            v'.IsCtor T'.name c.name ws ∧
            Terms.Resumed (sig.interpret ι) names r qs ls ps κ decl.varying
              (Nest.ofArgs (Nest.bindList g νs)) Ss gs ((c.fields hI.inst).nest decl.names)
              ((c.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs (Nest.bindList g νs)))
              ((c.fieldsAt hI.inst hI₂.levelSubst
                ((as'.uniform decl.varying).withVarying cs)).typesAt ts)
              ts.terms rs.terms ws := by
        rintro T' hT' c hc x₀ v cs ts hx ⟨_, _, _, _, _, rfl⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hT'
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (TypeDeclaration.mem_cases_of hj hc)
        obtain ⟨rs, ws, h₁, h₂, h₃⟩ := Term.Resumed.data_map_red (r' := Grade.one) (ς := Grade.one)
          (χ := Grade.one) (κ' := hI₂.sort) (D' := T'.name) h.interpret hI₂ hus hut hi
          ((P.uniform decl.varying).withVarying cs) ts hκ
        rw [InstanceArgs.varying_withVarying] at h₃
        exact ⟨rs, _, ws, h₁, (Computesι.redStar_iff hd ((RedStar.recursor (κ := hI₂.sort)
          hx.1 hκ).trans (.step h₂ (.refl _)))).2 (Whnf.ctor ..).computes, ⟨_, _, _, _, _, rfl⟩, h₃⟩
      refine .data h hI rfl hκ Z ⟨hY, fun _ => ⟨as₁.varying decl.varying, as₂.varying decl.varying,
          P.varying decl.varying, t, hc, by rw [InstanceArgs.withVarying_split]; exact .refl _,
          InstanceArgs.varying_levelEquiv fun e y hy => hP e y (Decidable.byContradiction fun h =>
            absurd (huq e y h) (Nat.not_lt.2 hy)), fun _ => .rfl, fun _ => by
          rw [InstanceArgs.withVarying_split]⟩⟩ hZl
        (fun _ T' hT' l hI' as' x y hxy => hk T' hT' l hI' as' hxy.1) ?_ ?_
      · intro T' hT' c hc l _ as₁' x y v ts hxy hx hv hn
        obtain ⟨_, _, cs, x₀, -, -, -, hx₀, hy₀⟩ := hxy.2 (TypeDeclaration.name_mem_names hT')
        obtain ⟨ts, rfl⟩ := Terms.exists_args ts hn
        obtain ⟨_, v', ws, -, hw, hv', hR⟩ := hred T' hT' c hc x₀ v cs ts ((hx₀ v).1 hx) hv
        exact ⟨v', ws, (hy₀ _).2 hw, hv', hR.length_eq⟩
      intro T' hT' c hc l hIl as₁' x y v v' ts ws hxy hx hy hv hv' hn
      obtain ⟨bs₁, bs₂, cs, x₀, hb, h₁, hcs, hx₀, hy₀⟩ := hxy.2 (TypeDeclaration.name_mem_names hT')
      obtain ⟨ts, rfl⟩ := Terms.exists_args ts hn
      obtain ⟨rs, _, ws', hT, hw, hw', hR⟩ := hred T' hT' c hc x₀ v cs ts ((hx₀ v).1 hx) hv
      cases Computesι.det hd ((hy₀ _).1 hy) hw
      obtain ⟨-, -, rfl⟩ := hv'.inj hw'
      refine hfields hr' T' hT' c hc bs₁ bs₂ hb l hIl as₁' h₁ hxy.1 ts.terms ws ?_
      have hq' : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
          Nesting.ofArgs (Nest.bindList q νs) y = .plain := fun e y hy =>
        Decidable.byContradiction fun h => absurd (huq e y h) (Nat.not_lt.2 hy)
      have hpos : TelPositions (innerBase q νs) (Nest.marks decl.names .inr) (innerNesting νs)
          (Nesting.ofArgs (Nest.bindList q νs)) ((c.fields hI.inst).atLevels σ) := by
        have hY₀ := hl _ _ _ (h₁.trans (.inst _ _ _ hL.symm (.refl _))) hxy.1
        have h := (hk T' hT' _ hI₀ _ hY₀).1 c hc
        rwa [hLs] at h
      have hn : @Eq (Nesting Position decl.scope) (Nesting.ofArgs (Nest.bindList g νs))
          (fun x => (innerNesting νs x).bind g') := funext fun e => funext fun x =>
        (innerNesting_bind g' νs e x).symm
      rw [← Telescope.nest_substLevels decl.names hI₂.levelSubst,
        ← Telescope.nestIn_substLevels (fun _ => none) hI₂.levelSubst, hn] at hR
      rw [Constructor.ResultTerms, ← Telescope.nest_substLevels decl.names hI₂.levelSubst] at hT
      refine Telescope.resumes_of_resumed (Θ' := (c.fields hI.inst).substLevels hI₂.levelSubst)
        (θa := ((as'.uniform decl.varying).withVarying cs).toSubst)
        (θb := ((P.uniform decl.varying).withVarying cs).toSubst) hS' ?_ ts ?_ hpos
        (innerNesting_bind _ νs) ?_ ?_ hR hT
      · intro D hD A₁ x₁ Ξ qs₁ ls₁ ps₁ b b' μs hμ hbb hY₁ hE₁
        obtain ⟨es₁, es₂, he, h₁, h₂⟩ := hEq hE₁
        rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
        refine ⟨hY₁, fun _ => ⟨es₁, es₂, _, x₁, he, h₁, ?_, fun _ => .rfl, fun _ => .rfl⟩⟩
        have hes := h₂.inst_varying
        rw [InstanceArgs.varying_withVarying] at hes
        refine hes.symm.trans (InstanceArgs.varying_levelEquiv fun e y hy => hbb e y ?_)
        obtain ⟨_, _, e', -, -⟩ := h₂.inst_inv_left
        obtain ⟨hΔ, -⟩ := Term.inst.inj e'
        cases Scope.extend_inj decl.varying hΔ
        exact Nesting.ofArgs_plain_of_ofArgs hμ.symm (hq' e y hy)
      · exact Telescope.substLevels_levelEquiv (fun i => (congrFun hLs i) ▸
          (hL.trans (hls.trans hls')).getFin hI₀.levels hI₂.levels i) _
      · intro e x
        have h := InstanceArgs.ReadsAs.withVarying (a := (as₂.uniform decl.varying).withVarying bs₂)
          (a' := (as₂.uniform decl.varying).withVarying cs) hr.levels hr.idle huq has
          (fun e x hx => by
            rw [InstanceArgs.toSubst_uniform_withVarying _ _ _ hx]
            exact .refl _)
          (fun e x _ => ((InstanceArgs.LevelEquiv.refl _).withVarying hcs).toSubst x) e x
        rw [InstanceArgs.varying_withVarying] at h
        exact Term.ReadsAs.map Sum.inl _ h
      · refine fun e x => .of_plain (fun hx => ?_) (Nest.bind_plain _)
        exact InstanceArgs.withVarying_toSubst_levelEquiv hcs x fun _ =>
          hP e x ((innerNesting_bind _ νs e x).symm.trans hx)
  nil {β E m Γ ν θ₁ θ₂} := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    cases hw
    exact .nil
  cons {β E m Γ ν ps' q' p A Θ θ₁ θ₂} hA hΘ := by
    intro names r qs ls ps κ Ss gs q g S E₁ a ts ws hr hp hw
    cases hp with
    | cons hpA hpΘ =>
    cases hw with
    | resumed hread hw hs =>
      refine .cons (fun _ => hA.2 hr hpA hread hw) (fun hn => ?_)
        fun b hb => hΘ b _ hb hr (hpΘ b _ hb) hs
      rw [hn] at hw
      cases hw
      rfl
    | action hn hw hs =>
      refine .cons (fun _ => ?_) (fun hp => nomatch hn.symm.trans hp)
        fun b hb => hΘ b _ hb hr (hpΘ b _ hb) hs
      have hE := hA.1 _ hn
      rw [hn] at hpA ⊢
      cases hpA with
      | direct hpA => exact .direct (hw _ hpA hE)

/-- A term that the reduction resumes at the second one of two types that hold related types at
their positions, or at a type read in its place, is resumed at the first one. -/
theorem NestPos.resumed (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) {β : Type} {E : β → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ b A₁ A₂ A₁' A₂', E b A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E b A₁' A₂') {use : NestUse} {ν ν₂ : Nest β} {A₁ A₂ : Term 0 []}
    (h : NestPos sig ι E use ν ν₂ A₁ A₂) : ResumedMotive sig ι E ν A₁ A₂ :=
  (NestPos.induction hd (PosInduction.resumed hd hpre hU) hE h).2

end Sic.Core
