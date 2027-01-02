module

public import Sic.Core.Evaluation
public import Sic.Core.Skeletal.Erasure.Nested

/-!
# Evaluation

This module defines the values, the heap and the evaluation of annex 20, and the program that the
erasure of a signature gives.
The definitions are those of RFC 36, with the skeletons, beside those of `Sic/Core/Evaluation.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading Sic.Math

/-- A value at run time.
Each address that a value holds comes with the multiplicity and the requirement of its position,
which bound the uses of the value at this address and its ownership at run time.
The cases and the addresses are counted from `0`, while the RFC counts them from `1`.
RFC: `\mathsf{syntax}_V` -/
inductive Value where
  /-- `↯`. -/
  | erased
  /-- `cᵢ(ℓ̄ ▶ π̄ ◀ ϱ̄)`. -/
  | ctor (i : Nat) (πs ϱs : List Multiplicity) (as : List Nat)
  /-- `⟨E; P̄; ℓ̄ ▶ π̄ ◀ ϱ̄⟩`. -/
  | corec (n : Nat) (E : List Nat) (Ps : TargetCorecBranches n) (πs ϱs : List Multiplicity)
      (as : List Nat)
  /-- `bind_π(ℓ)`: the cell of a variable bound to the address `ℓ` by a binder of multiplicity `π`.
  -/
  | cell (π : Multiplicity) (a : Nat)
  /-- The value at the address `ℓ` of an instance of the type at the index `j` of a block of codata
  types that has a map, whose positions the closure of the environment `E` and of the branches `P̄`
  resumes: an observation of it by the destructor of a case observes the value at `ℓ`, then resumes
  the result by the resumption of the result of this case in `ks`, unfolded by the maps of the
  types of the block. -/
  | resumed (n : Nat) (E : List Nat) (Ps : TargetCorecBranches n) (ks : ResumptionCases) (j a : Nat)

/-- `H`: the heap, the value at each address, the first one at `0`. -/
abbrev Heap : Type := List Value

/-- `(H, bind_π̄(ℓ̄))`: the heap `H` followed by the cells that a binder allocates for its
variables, bound to the addresses `ℓ̄`.
RFC: `\mathsf{bind}_H` -/
def Heap.bind (H : Heap) (πs : List Multiplicity) (as : List Nat) : Heap :=
  H ++ List.zipWith Value.cell πs as

/-- A program of the target language: the body of each constant at each instance of its qualities
and of its grades, a closed term, when the program defines it. -/
abbrev Program : Type := Name → List Quality → List Grade → Option (Target 0)

/-- The body of the constant `f` at the instance of the qualities `qs` and of the grades `ps`,
erased by `S`, when the entry defines it in the mode `11ᵐ`, the mode of the only constants to which
the positions that the erasure by `S^{11ᵐ}` keeps in a term of this mode refer. -/
def Entry.compile (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] (f : Name)
    (qs : List Quality) (ps : List Grade) : Entry → Option (Target 0)
  | .constantDefinition d =>
    if d.name = f ∧ d.mode = .oneOne then
      if hqp : Instance.AsMany d.sorts d.grades qs ps then
        some (Term.erase sig S Scope.FirstOrder.nil (d.body hqp.inst))
      else none
    else none
  | _ => none

/-- `⌊Σ⌋_S`: the program of the signature `sig`, erased by the set of grades `S`, which takes each
constant from the last entry of `sig` that defines it.
RFC: `\mathsf{erase}_\Sigma` -/
def Signature.compile (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] : Program :=
  fun f qs ps => sig.findSome? (Entry.compile sig S f qs ps)

/-- The branch at a position of the branches of a recursor of the target language. -/
def TargetBranches.get {n : Nat} : TargetBranches n → Nat →
    Option (Σ a b, (Fin a → Multiplicity) × (Fin a → Multiplicity) × (Fin b → Multiplicity) ×
      (Fin b → RecursiveResult) × Target (n + (a + b)))
  | .nil, _ => none
  | .cons a b πs κs πs' ks N _, 0 => some ⟨a, b, πs, κs, πs', ks, N⟩
  | .cons _ _ _ _ _ _ _ Ns, i + 1 => Ns.get i

/-- The branch at a position of the branches of a corecursor of the target language. -/
def TargetCorecBranches.get {n : Nat} : TargetCorecBranches n → Nat →
    Option (Resumption × Σ b c, (Fin b → Multiplicity) × (Fin b → Multiplicity) ×
      (Fin c → Multiplicity) × (Fin c → Multiplicity) × ResultOwnership Multiplicity c ×
      Multiplicity × Target (n + (b + c)))
  | .nil, _ => none
  | .cons o b c πs ϱs πs' ϱs' ψ ς N _, 0 => some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩)
  | .cons _ _ _ _ _ _ _ _ _ _ Ns, i + 1 => Ns.get i

/-- `H ⊢ unpack_k(ℓ) = ℓ̄ ▶ π̄ ◀ ϱ̄`: the addresses of the `k` entries of a state that the value at
the address `ℓ` packs in nested pairs, with the multiplicities and the requirements at which the
pairs store them. -/
inductive Unpack : Heap → Nat → Nat → List Multiplicity → List Multiplicity → List Nat → Prop where
  /-- No entry: the end of the pairs, the unit of the prelude, which holds nothing since its value
  is never read.
  RFC: `\mathsf{unpack}_\Downarrow.0` -/
  | zero {H : Heap} {x i : Nat} (h : H[x]? = some (.ctor i [] [] [])) : Unpack H 0 x [] [] []
  /-- A pair of an entry and of the others.
  RFC: `\mathsf{unpack}_\Downarrow.{,}` -/
  | pair {H : Heap} {k x y z : Nat} {π π' ϱ ϱ' : Multiplicity} {πs ϱs : List Multiplicity}
      {ss : List Nat} (h : H[x]? = some (.ctor 0 [π, π'] [ϱ, ϱ'] [y, z]))
      (hs : Unpack H k z πs ϱs ss) :
      Unpack H (k + 1) x (π :: πs.map (π' * ·)) (ϱ :: ϱs.map (ϱ' * ·)) (y :: ss)

mutual

/-- `H ⊢ ⟨E; P̄⟩ ↻_ϰ ℓ ◀ ψ ⇓ ℓ'; H'`: the value at the address `ℓ` that the branch of a destructor
of the ownership at run time `ψ` of its result gives, resumed into the value at the address `ℓ'` of
the observation. -/
inductive EvalResume : Heap → (n : Nat) → List Nat → TargetCorecBranches n → Resumption →
    {c : Nat} → ResultOwnership Multiplicity c → Nat → Nat → Heap → Prop where
  /-- The branch resumes no state.
  RFC: `\mathsf{resume}_\Downarrow.\bot` -/
  | none {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {w : Nat} : EvalResume H n E Ps .none ψ w w H
  /-- `next(ℓ₁)`: a new closure from the state that `ℓ₁` packs.
  RFC: `\mathsf{resume}_\Downarrow.\mathsf{next}` -/
  | next {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {π ϱ : Multiplicity} {πs ϱs : List Multiplicity}
      {k w ℓ₁ : Nat} {ss : List Nat} (h : H[w]? = some (.ctor 0 [π] [ϱ] [ℓ₁]))
      (hs : Unpack H k ℓ₁ πs ϱs ss) :
      EvalResume H n E Ps (.unpack k) ψ w H.length
        (H ++ [.corec n E Ps (πs.map (π * ·)) (ϱs.map (ϱ * ·)) ss])
  /-- `next(ℓ₁)`, for an erased state: a new closure whose entries stand at the address `ℓ₁`, at the
  multiplicity `0`, so that the state is never used.
  RFC: `\mathsf{resume}_\Downarrow.\text{↯}` -/
  | erased {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ϱ : Multiplicity} {k w ℓ₁ : Nat}
      (h : H[w]? = some (.ctor 0 [.zero] [ϱ] [ℓ₁])) :
      EvalResume H n E Ps (.erased k) ψ w H.length
        (H ++ [.corec n E Ps (List.replicate k .zero) (List.replicate k .zero)
          (List.replicate k ℓ₁)])
  /-- `done(ℓ₁)`: the term already built `ℓ₁`, whose field lets the branch use its value and gives
  it the ownership that the observation gives the result.
  The resumption resumes a state.
  RFC: `\mathsf{resume}_\Downarrow.\mathsf{done}` -/
  | done {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {π ϱ : Multiplicity} {o : Resumption} {w ℓ₁ : Nat}
      (ho : o.IsLeaf) (h : H[w]? = some (.ctor 1 [π] [ϱ] [ℓ₁]))
      (hπ : π ≠ .zero) (hϱ : ψ.constant.getD .omega ≤ ϱ) : EvalResume H n E Ps o ψ w ℓ₁ H
  /-- The value at the address `ℓ₁` of an instance of a codata type that has a map, whose positions
  a new value resumes when it is observed, by wrapping it with the closure.
  RFC: `\mathsf{resume}_\Downarrow.\mathsf{nest}` -/
  | codata {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ks : ResumptionCases} {j ℓ₁ : Nat} :
      EvalResume H n E Ps (.codata ks j) ψ ℓ₁ H.length (H ++ [.resumed n E Ps ks j ℓ₁])
  /-- The value at the address `w` of an instance of the type `j` of a block of data types that has
  a map, a constructor of the type `j`, whose fields the evaluation resumes, into a new constructor
  of the same multiplicities and requirements.
  RFC: `\mathsf{resume}_\Downarrow.\mu` -/
  | data {H H' : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ks : ResumptionCtors} {fs : ResumptionFields}
      {i j w : Nat} {πs ϱs : List Multiplicity} {as as' : List Nat}
      (h : H[w]? = some (.ctor i πs ϱs as)) (hi : ks.get i = some (j, fs))
      (hs : EvalResumeFields H n E Ps ks fs as as' H') :
      EvalResume H n E Ps (.data ks j) ψ w H'.length (H' ++ [.ctor i πs ϱs as'])
  /-- The value `↯` at the address `w` of an instance of a block of data types that has a map,
  which the run never reads, so that it stays as it is.
  RFC: `\mathsf{resume}_\Downarrow.\mu\text{↯}` -/
  | dataErased {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ks : ResumptionCtors} {j w : Nat}
      (h : H[w]? = some .erased) : EvalResume H n E Ps (.data ks j) ψ w w H
  /-- `next(ℓ₁)`, at the multiplicity `ω`, in the branch of a nested result whose field is the
  variable `0`: a new cell of the multiplicity `ω` that binds `ℓ₁`, and a new closure of the same
  branches whose field is this cell.
  RFC: `\mathsf{resume}_\Downarrow.\mathsf{rebind}` -/
  | rebind {H : Heap} {n : Nat} {E E' : List Nat} {Ps : TargetCorecBranches n} {c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ϱ : Multiplicity} {c₀ w ℓ₁ : Nat}
      (hE : E = c₀ :: E') (h : H[w]? = some (.ctor 0 [.omega] [ϱ] [ℓ₁])) :
      EvalResume H n E Ps .rebind ψ w (H.length + 1)
        (H ++ [.cell .omega ℓ₁, .corec n (H.length :: E') Ps [] [] []])

/-- `H ⊢ ⟨E; P̄⟩ ↻_ϰ̄ ℓ̄ ⇓ ℓ̄'; H'`: the values at the addresses `ℓ̄` of the fields of a constructor
of a block of data types whose map has the resumptions `ks`, resumed into the values at the
addresses `ℓ̄'`, each at the ownership `1` that a field of a constructor gives its value. -/
inductive EvalResumeFields : Heap → (n : Nat) → List Nat → TargetCorecBranches n →
    ResumptionCtors → ResumptionFields → List Nat → List Nat → Heap → Prop where
  /-- No field.
  RFC: `\mathsf{fields}_\Downarrow.\varepsilon` -/
  | nil {H : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {ks : ResumptionCtors} : EvalResumeFields H n E Ps ks .nil [] [] H
  /-- The first field, resumed by its resumption unfolded by the map of the block, and the others.
  RFC: `\mathsf{fields}_\Downarrow.{,}` -/
  | cons {H H₁ H₂ : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {ks : ResumptionCtors} {ρ : Multiplicity} {ϰ : Resumption} {fs : ResumptionFields}
      {a a' : Nat} {as as' : List Nat}
      (h : EvalResume H n E Ps (ϰ.unfold (.data ks))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) a a' H₁)
      (hs : EvalResumeFields H₁ n E Ps ks fs as as' H₂) :
      EvalResumeFields H n E Ps ks (.cons ρ ϰ fs) (a :: as) (a' :: as') H₂

end

/-- `recursions(w̄, π̄', b)`: the multiplicity of the recursions that a branch of a recursor runs on
its field at the position `b`.
A recursion runs once, but its result is read as its binder allows, and the factor of the result,
times the multiplicity of the recursor, bounds the uses of the field that a read of it makes.
The premise of `(ι_⇓)` multiplies these recursions by the multiplicity of the recursor.
RFC: `\mathsf{recursions}_{\bar w, \bar\pi', b}` -/
def recursionsAt : List RecursiveResult → List Multiplicity → Nat → Multiplicity
  | k :: ks, π :: πs, b =>
    (if k.fieldPosition = some b then π * k.factor else .zero) + recursionsAt ks πs b
  | _, _, _ => .zero

mutual

/-- `𝒫; ϖ; H; E ⊢ M ⇓ ℓ; H'; 𝒯`: the term `M` of the target language evaluates, at the weight `ϖ`,
in the environment `E` of the addresses of the cells of its variables, the last one first, and the
heap `H`, to the address `ℓ` of its value in the heap `H'`, reading the cells `𝒯`, in order, one for
each access to a variable.
The weight is the multiplicity of the uses of the value, so that each cell that the run allocates
has the multiplicity of its binder times the weight.
Its counterpart in ADE is for the weight.

ADE: [`∣_∣≡_`][ADE], in `Graded/Heap/Untyped.agda`. -/
inductive Eval (𝒫 : Program) : {n : Nat} → Multiplicity → Heap → List Nat → Target n → Nat → Heap →
    List Nat → Prop where
  /-- A variable reads its cell, which gives the address of its value.
  RFC: `\mathsf{eval}_x` -/
  | var {ϖ : Multiplicity} {n : Nat} {H : Heap} {E : List Nat} {x : Fin n} {c : Nat}
      {π : Multiplicity} {a : Nat} (h : E[(x : Nat)]? = some c) (hc : H[c]? = some (.cell π a)) :
      Eval 𝒫 ϖ H E (.var x) a H [c]
  /-- A constant evaluates its body in the program, a closed term.
  RFC: `\mathsf{eval}_f` -/
  | const {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat} {f : Name}
      {qs : List Quality} {ps : List Grade} {M : Target 0} {a : Nat} {R : List Nat}
      (h : 𝒫 f qs ps = some M) (hM : Eval 𝒫 ϖ H [] M a H' R) :
      Eval 𝒫 (n := n) ϖ H E (.const f qs ps) a H' R
  /-- `↯` allocates itself.
  RFC: `\mathsf{eval}_{\text{↯}}` -/
  | erased {ϖ : Multiplicity} {n : Nat} {H : Heap} {E : List Nat} :
      Eval 𝒫 (n := n) ϖ H E .erased H.length (H ++ [.erased]) []
  /-- A constructor evaluates its fields, in order, each at the weight times its multiplicity, and
  allocates itself with their addresses, at their multiplicities.
  RFC: `\mathsf{eval}_c` -/
  | ctor {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat} {i : Nat} {Ms : Targets n}
      {as : List Nat} {R : List Nat} (hs : EvalAll 𝒫 ϖ H E Ms as H' R) :
      Eval 𝒫 ϖ H E (.ctor i Ms) H'.length
        (H' ++ [.ctor i Ms.multiplicities Ms.requirements as]) R
  /-- A recursor evaluates its term, at the weight times its multiplicity, then eliminates its
  value.
  RFC: `\mathsf{eval}_{\mathsf{rec}}` -/
  | recursor {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {M : Target n} {Ns : TargetBranches n} {a b : Nat} {R₁ R₂ : List Nat}
      (h : Eval 𝒫 (ϖ * ρ) H₁ E M a H₂ R₁) (hr : EvalRec 𝒫 ϖ H₂ E ρ ϱ Ns a b H₃ R₂) :
      Eval 𝒫 ϖ H₁ E (.recursor ρ ϱ M Ns) b H₃ (R₁ ++ R₂)
  /-- An observation evaluates its term, then its arguments, in order, each at the weight times its
  multiplicity, then observes the value of its term, with the multiplicities and the requirements of
  the arguments, the ownership of the result and the ownership that the destructor requires of the
  value.
  RFC: `\mathsf{eval}_d` -/
  | obs {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ H₄ : Heap} {E : List Nat} {M : Target n} {i c : Nat}
      {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity} {Ms : Targets n} {a b : Nat}
      {bs : List Nat} {R₁ R₂ R₃ : List Nat} (h : Eval 𝒫 ϖ H₁ E M a H₂ R₁)
      (hs : EvalAll 𝒫 ϖ H₂ E Ms bs H₃ R₂)
      (ho : EvalObs 𝒫 ϖ H₃ a i ψ ς Ms.multiplicities Ms.requirements bs b H₄ R₃) :
      Eval 𝒫 ϖ H₁ E (.obs M i ψ ς Ms) b H₄ (R₁ ++ (R₂ ++ R₃))
  /-- A corecursor evaluates its state, in order, each entry at the weight times its multiplicity,
  and allocates its closure, with the multiplicities of the entries.
  RFC: `\mathsf{eval}_{\mathsf{corec}}` -/
  | corec {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat} {Ms : Targets n}
      {Ps : TargetCorecBranches n} {as : List Nat} {R : List Nat}
      (hs : EvalAll 𝒫 ϖ H E Ms as H' R) :
      Eval 𝒫 ϖ H E (.corec Ms Ps) H'.length
        (H' ++ [.corec n E Ps Ms.multiplicities Ms.requirements as]) R

/-- `𝒫; ϖ; H; E ⊢ M̄ ⇓ ℓ̄; H'; 𝒯`: the terms evaluate, the first one first, to the addresses `ℓ̄`,
each at the weight `ϖ` times its multiplicity. -/
inductive EvalAll (𝒫 : Program) : {n : Nat} → Multiplicity → Heap → List Nat → Targets n →
    List Nat → Heap → List Nat → Prop where
  /-- No term.
  RFC: `\mathsf{eval}_{\bar M}.\varepsilon` -/
  | nil {ϖ : Multiplicity} {n : Nat} {H : Heap} {E : List Nat} :
      EvalAll 𝒫 (n := n) ϖ H E .nil [] H []
  /-- The first term, then the others.
  RFC: `\mathsf{eval}_{\bar M}.{,}` -/
  | cons {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {M : Target n}
      {Ms : Targets n} {a : Nat} {as : List Nat} {R₁ R₂ : List Nat} {π ϱ : Multiplicity}
      (h : Eval 𝒫 (ϖ * π) H₁ E M a H₂ R₁) (hs : EvalAll 𝒫 ϖ H₂ E Ms as H₃ R₂) :
      EvalAll 𝒫 ϖ H₁ E (.cons π ϱ M Ms) (a :: as) H₃ (R₁ ++ R₂)

/-- `𝒫; ϖ; H; E ⊢ rec_ρ ℓ ◀ ϱ with N̄ ⇓ ℓ'; H'; 𝒯`: the recursor of the multiplicity `ρ`, of the
requirement `ϱ` of the recursion of its block, with the branches `N̄`, eliminates the constructor at
the address `ℓ` by the branch of its case.
The evaluation is stuck when the branch uses a field, by its cell and by the recursions on it, more
than the constructor allows, or assumes of a field or of the term of a level of the recursion more
ownership than the requirement of the field allows. -/
inductive EvalRec (𝒫 : Program) : {n : Nat} → Multiplicity → Heap → List Nat → Multiplicity →
    Multiplicity → TargetBranches n → Nat → Nat → Heap → List Nat → Prop where
  /-- RFC: `\iota_\Downarrow` -/
  | iota {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {a v : Nat} {i : Nat} {πs₀ ϱs₀ : List Multiplicity} {as : List Nat}
      {a' b : Nat} {πs κs : Fin a' → Multiplicity} {πs' : Fin b → Multiplicity}
      {ks : Fin b → RecursiveResult} {N : Target (n + (a' + b))} {rs : List Nat}
      {R₁ R₂ : List Nat}
      (h : H₁[a]? = some (.ctor i πs₀ ϱs₀ as)) (hN : Ns.get i = some ⟨a', b, πs, κs, πs', ks, N⟩)
      (ha : as.length = a')
      (hπ : ∀ l : Fin a', ∃ π₀, πs₀[(l : Nat)]? = some π₀ ∧
        ρ * π₀ ≤ πs l + ρ * recursionsAt (List.ofFn ks) (List.ofFn πs') l)
      (hκ : ∀ l : Fin a', ∃ π₀ ϱ₀, πs₀[(l : Nat)]? = some π₀ ∧ ϱs₀[(l : Nat)]? = some ϱ₀ ∧
        κs l ≤ ϱ₀ * (ρ * π₀))
      (hϱ : ∀ (j : Fin b) (l : Nat), ks j = .field l → ∃ π₀ ϱ₀, πs₀[l]? = some π₀ ∧
        ϱs₀[l]? = some ϱ₀ ∧ ϱ ≤ ϱ₀ * (ρ * π₀))
      (hr : EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (List.ofFn ks) (List.ofFn πs') rs H₂ R₁)
      (hv : Eval 𝒫 ϖ (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs))
        ((List.range' H₂.length (as ++ rs).length).reverse ++ E) N v H₃ R₂) :
      EvalRec 𝒫 ϖ H₁ E ρ ϱ Ns a v H₃ (R₁ ++ R₂)

/-- `𝒫; ϖ; H; E ⊢ rec_ρ ℓ̄ ◀ ϱ with N̄ ← w̄ ▶ π̄' ⇓ ℓ̄'; H'; 𝒯`: the recursive results of a branch,
in order, each at the weight `ϖ` times the multiplicity of its binder in `π̄'`. -/
inductive EvalResults (𝒫 : Program) : {n : Nat} → Multiplicity → Heap → List Nat → Multiplicity →
    Multiplicity → TargetBranches n → List Nat → List RecursiveResult → List Multiplicity →
    List Nat → Heap → List Nat → Prop where
  /-- No result.
  RFC: `\mathsf{results}_\Downarrow.\varepsilon` -/
  | nil {ϖ : Multiplicity} {n : Nat} {H : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {as : List Nat} : EvalResults 𝒫 ϖ H E ρ ϱ Ns as [] [] [] H []
  /-- An erased result, `↯`, then the others.
  RFC: `\mathsf{results}_\Downarrow.\text{↯}` -/
  | erased {ϖ : Multiplicity} {n : Nat} {H₁ H₂ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {as : List Nat} {ks : List RecursiveResult} {π : Multiplicity}
      {πs : List Multiplicity} {rs : List Nat} {R : List Nat}
      (hs : EvalResults 𝒫 ϖ (H₁ ++ [.erased]) E ρ ϱ Ns as ks πs rs H₂ R) :
      EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (.erased :: ks) (π :: πs) (H₁.length :: rs) H₂ R
  /-- The recursor on the field at the position `j`, then the others.
  RFC: `\mathsf{results}_\Downarrow.\mathsf{rec}` -/
  | recursor {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {as : List Nat} {j a r : Nat} {ks : List RecursiveResult}
      {π : Multiplicity} {πs : List Multiplicity} {rs : List Nat} {R₁ R₂ : List Nat}
      (hj : as[j]? = some a) (h : EvalRec 𝒫 (ϖ * π) H₁ E ρ ϱ Ns a r H₂ R₁)
      (hs : EvalResults 𝒫 ϖ H₂ E ρ ϱ Ns as ks πs rs H₃ R₂) :
      EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (.field j :: ks) (π :: πs) (r :: rs) H₃ (R₁ ++ R₂)
  /-- The corecursor of the shape `Ξ` on the field at the position `j`, `j.Ξ`, in the scope of the
  recursor with a cell for the field, then the others.
  The variable `x` of the field, which the RFC names apart from the scope, is the de Bruijn index
  `0`.
  RFC: `\mathsf{results}_\Downarrow.\mathsf{nest}` -/
  | nested {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {as : List Nat} {j a r : Nat} {Ξ : Shape}
      {ks : List RecursiveResult} {π : Multiplicity} {πs : List Multiplicity} {rs : List Nat}
      {R₁ R₂ : List Nat} (hl : as[j]? = some a)
      (h : Eval 𝒫 (ϖ * π) (H₁ ++ [.cell ((ϖ * π) * (Ξ.factor * ρ)) a]) (H₁.length :: E)
        (Target.nested ρ ϱ Ξ Ns) r H₂ R₁)
      (hs : EvalResults 𝒫 ϖ H₂ E ρ ϱ Ns as ks πs rs H₃ R₂) :
      EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (.nested j Ξ :: ks) (π :: πs) (r :: rs) H₃ (R₁ ++ R₂)

/-- `𝒫; ϖ; H ⊢ ℓ.dᵢ(ℓ̄ ▶ π̄ ◀ ϱ̄) ◀ ψ ◀ ς ⇓ ℓ'; H'; 𝒯`: the observation of the closure at the
address `ℓ` by the destructor of the case `i`, of the ownership at run time `ψ` of its result and
requiring the ownership at run time `ς` of the closure, applied to the arguments at the addresses
`ℓ̄`, at the multiplicities `π̄` and the requirements `ϱ̄`.
The evaluation is stuck when the branch of the case uses an entry of its state or an argument more
than the closure or the observation allows, or assumes ownerships that they do not give. -/
inductive EvalObs (𝒫 : Program) : Multiplicity → Heap → Nat → Nat → {c : Nat} →
    ResultOwnership Multiplicity c → Multiplicity → List Multiplicity → List Multiplicity →
    List Nat → Nat → Heap → List Nat → Prop where
  /-- RFC: `\beta_\Downarrow` -/
  | beta {ϖ : Multiplicity} {H₁ H₂ H₃ : Heap} {a i c₀ : Nat}
      {ψ₀ : ResultOwnership Multiplicity c₀} {ς₀ : Multiplicity}
      {πs₁ ϱs₁ πs₂ ϱs₂ : List Multiplicity}
      {bs : List Nat} {v w : Nat} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {ss : List Nat} {o : Resumption} {b c : Nat} {πs ϱs : Fin b → Multiplicity}
      {πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
      {N : Target (n + (b + c))} {R : List Nat}
      (h : H₁[a]? = some (.corec n E Ps πs₁ ϱs₁ ss))
      (hP : Ps.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩)) (hb : ss.length = b)
      (hc : bs.length = c)
      (hπ₁ : ∀ j : Fin b, ∃ π₁, πs₁[(j : Nat)]? = some π₁ ∧ π₁ ≤ πs j)
      (hπ₂ : ∀ j : Fin c, ∃ π₂, πs₂[(j : Nat)]? = some π₂ ∧ π₂ ≤ πs' j)
      (hϱ₁ : ∀ j : Fin b, ∃ ϱ₁, ϱs₁[(j : Nat)]? = some ϱ₁ ∧ ϱs j * πs j ≤ ϱ₁ * πs j)
      (hϱ₂ : ∀ j : Fin c, ∃ ϱ₂, ϱs₂[(j : Nat)]? = some ϱ₂ ∧ ϱs' j ≤ ϱ₂)
      (hψ : (⟨c₀, ψ₀⟩ : Σ c, ResultOwnership Multiplicity c) = ⟨c, ψ⟩) (hς : ς ≤ ς₀)
      (hw : Eval 𝒫 ϖ (H₁.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (ss ++ bs))
        ((List.range' H₁.length (ss ++ bs).length).reverse ++ E) N w H₂ R)
      (hr : EvalResume H₂ n E Ps o ψ w v H₃) : EvalObs 𝒫 ϖ H₁ a i ψ₀ ς₀ πs₂ ϱs₂ bs v H₃ R
  /-- The observation of a value whose positions are resumed: the observation of the value that it
  wraps by the same destructor, resumed by the resumption of the result of this destructor, unfolded
  by the maps of the types of its block.
  The positions below a map are owned `1`, so that a term already built there must be.
  RFC: `\beta_\Downarrow.\varkappa` -/
  | resumed {ϖ : Multiplicity} {H₁ H₂ H₃ : Heap} {a i c₀ : Nat}
      {ψ₀ : ResultOwnership Multiplicity c₀} {ς₀ : Multiplicity} {πs₂ ϱs₂ : List Multiplicity}
      {bs : List Nat} {v w : Nat} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
      {ks : ResumptionCases} {ρ : Multiplicity} {o : Resumption} {j ℓ : Nat} {R : List Nat}
      (h : H₁[a]? = some (.resumed n E Ps ks j ℓ)) (hk : ks.get i = some (j, ρ, o))
      (ho : EvalObs 𝒫 ϖ H₁ ℓ i ψ₀ ς₀ πs₂ ϱs₂ bs w H₂ R)
      (hr : EvalResume H₂ n E Ps (o.unfold (.codata ks))
        (⟨some .one, fun _ => none⟩ : ResultOwnership Multiplicity 0) w v H₃) :
      EvalObs 𝒫 ϖ H₁ a i ψ₀ ς₀ πs₂ ϱs₂ bs v H₃ R

end

end Sic.Core.Skeletal
