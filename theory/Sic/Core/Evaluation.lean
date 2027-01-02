module

public import Sic.Core.Erasure.Nested

/-!
# Evaluation

This module defines the evaluation of annex 20 of RFC 36, which runs the target language of the
erasure by the calling convention of Sic.
The judgment `𝒫; H; E ⊢ M ⇓ ℓ; H'; 𝒯` evaluates the term `M` of the target language, in the
environment `E` of the addresses of the cells of its variables and the heap `H`, to the address `ℓ`
of its value in the heap `H'`, reading the cells `𝒯`, the constants being those of the program `𝒫`,
the erasure of a signature.

The convention is the call by value, everywhere: the fields of a constructor, the arguments of an
observation, the entries of the state of a corecursor and the recursive results of a branch of a
recursor are evaluated before they are bound, so that a variable is bound to the address of a value,
and an access to a variable reads it, without computing anything.
Each binding allocates a cell for each of its variables, `bind_π(ℓ)`, which holds the address `ℓ` of
its value and the multiplicity `π` of its binder, and an access to the variable reads its cell,
which the evaluation records, so that the cells read by a run count the uses at run time of each
binding, while the heap stays immutable.
The evaluation runs at a weight, the multiplicity of the uses of the value that it computes.
A position evaluates its term once, and its value is then used as many times as the multiplicity of
the position, so that the term of a position runs at the weight times this multiplicity.
Each cell that the run allocates has the multiplicity of its binder times the weight, since a
variable bound while a value is computed, which a closure of the value captures, is read once for
each use of the value, which shares a single cell.
A value stores each address that it holds, a field of a constructor, an entry of the state of a
closure, at the multiplicity of its position, and an observation passes its arguments at theirs.
These multiplicities bound the uses of a value through the position, which a closure observed again
would otherwise exceed.
A value also stores with each address the requirement at run time of its position on the ownership
of the value, and an observation passes the requirements of its arguments, the ownership at run time
of the result of its destructor and the ownership at run time that its destructor requires of the
value that it observes.
The recursor and the observation check that the branch that they run uses its variables within these
multiplicities, the recursor of the multiplicity `ρ` reading each field `ρ` times its multiplicity.
They also check that the ownerships that the branch gives its variables are within those that the
requirements allow, that the ownership of the result is the one that the observation expects, and
that the ownership that the branch assumes of the value that it observes is within the one that the
observation requires.
The evaluation is stuck when one of these checks fails.
A recursor of the multiplicity `0` on the value `↯` runs the branch of the only case that it holds,
all of whose fields are this `↯`, and recurses on `↯` again for each recursive result that the
branch computes, so that no term stands for the one that the erasure removed.
The values are `↯`, the constructors applied to the addresses of their fields, and the closures of
the corecursors, which hold their environment, their branches and the addresses of their state.
A corecursor computes nothing until it is observed, and each observation runs the branch of its
destructor again, without keeping its result, so that the laziness is explicit, a closure that the
program builds, and the sharing too, a variable that it binds.
A nested result of a branch of a recursor is such a closure, the corecursor that
`Sic/Core/Erasure/Nested.lean` builds from the branches of the recursor and the shape of the result,
which captures the scope of the recursor with a cell for the field, so that each of its observations
runs the recursor on an observation of the field.
A constant is unfolded at each of its uses, as the rule `(δ_⟶)` of the reduction unfolds a constant
whose type is not a proposition, rather than evaluated once: the program has no state of its own.

The evaluation is big-step: the guarantees on the uses at run time and on the ownership count the
uses of a whole run, which the heap at its end gives, rather than the state of an intermediate step.
The heap is a list of values, the address of a value being its position, and each allocation puts
the new value at its end.

The branch of a destructor that is recursive gives a position, of the type of positions of the
prelude, whose constructors `next` and `done` are the cases `0` and `1` of its block.
The evaluation resumes it, as the rule `(β_⟶)` of the reduction does, into a new closure of the same
branches from the state that `next` packs, the entries of the state being the first fields of the
nested pairs of the prelude, each the case `0` of its block, or into the term already built that
`done` holds.
The branch of a destructor whose result nests positions below a codata type that has a map gives an
instance of this type, whose positions the evaluation resumes when they are observed: a new value of
the heap wraps the value of the branch with the closure, and each observation of it observes the
value that it wraps by the same destructor, then resumes the result by the resumption of the result
of this destructor, where the map resumes the types of its own block by itself again.
The branch of a destructor whose result nests positions below a data type that has a map gives an
instance of this type, whose positions the evaluation resumes at once, since a constructor computes
nothing when it is read: it rebuilds the constructor into a new one of the same multiplicities and
requirements, whose fields it resumes, each by the resumption of its field, where the map resumes
the types of its own block by itself again, at the ownership `1` that a field gives its value.
The value `↯` of an instance stays as it is, since it holds no address, and so no position to
resume.

[Eriksson, Abel and Danielsson](https://doi.org/10.1145/3828677) run a machine with a heap, an
environment and a stack, by the call by name, to prove the resource correctness of their usage.
The evaluation here is by value, without a stack, and records the reads of the cells instead of
updating the grades of the heap.
Their machine likewise eliminates a pair only by a continuation of the same grade, [`prodʷₕ`][ADE]
in `Graded/Heap/Reduction.agda`, as the recursor and the observation check the multiplicities here.
It allocates its heap entries at the grade of the binder times the multiplicity of the stack,
[`∣_∣≡_`][ADE] in `Graded/Heap/Untyped.agda`, as the weight multiplies the multiplicities of the
cells here.
-/

@[expose] public section

namespace Sic.Core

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

/-- `H ⊢ E ↦ ℓ̄`: the addresses `E` are cells of the heap `H` that bind the addresses `ℓ̄`, one by
one.
RFC: `\mapsto_H` -/
def Heap.Binds (H : Heap) : List Nat → List Nat → Prop
  | [], [] => True
  | c :: E, a :: as => (∃ π, H[c]? = some (.cell π a)) ∧ Heap.Binds H E as
  | _, _ => False

/-- A program of the target language: the body of each constant at each instance of its qualities
and of its grades, a closed term, when the program defines it. -/
abbrev Program : Type := Name → List Quality → List Grade → Option (Target 0)

theorem Scope.FirstOrder.nil : Scope.FirstOrder [] := fun _ h => nomatch h

/-- The body of the constant `f` at the instance of the qualities `qs` and of the grades `ps`,
erased by `S`, when the entry defines it in the mode `11ᵐ`, the mode of the only constants to which
the positions that the erasure by `S^{11ᵐ}` keeps in a term of this mode refer. -/
def Entry.compile (sig : Signature) (S : Set Grade) [DecidablePred (· ∈ S)] (f : Name)
    (qs : List Quality) (ps : List Grade) : Entry → Option (Target 0)
  | .constantDefinition d =>
    if d.name = f ∧ d.mode = .oneOne then
      if hqp : Instance.AsMany d.sorts d.grades qs ps then
        some ((d.body hqp.inst).erase sig S Scope.FirstOrder.nil)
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
  which holds no address, and so no position to resume, so that it stays as it is.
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

theorem recursionsAt_ne_zero {l : Nat} {k : RecursiveResult} {π : Multiplicity}
    (hk : k.fieldPosition = some l) (hπ : π * k.factor ≠ .zero) :
    {ks : List RecursiveResult} → {πs : List Multiplicity} → {j : Nat} →
      ks[j]? = some k → πs[j]? = some π → recursionsAt ks πs l ≠ .zero
  | k' :: ks, π' :: πs, 0, hk', hπ' => by
    cases hk'
    cases hπ'
    simp only [recursionsAt, hk, ↓reduceIte]
    exact Multiplicity.add_ne_zero_left _ _ hπ
  | k' :: ks, π' :: πs, j + 1, hk', hπ' => by
    simp only [recursionsAt]
    exact Multiplicity.add_ne_zero_right _ _
      (recursionsAt_ne_zero hk hπ (ks := ks) (πs := πs) (j := j) (by simpa using hk')
        (by simpa using hπ'))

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
  value, with its only case.
  The trial departs from this rule of the RFC, which has no only case.
  RFC: `\mathsf{eval}_{\mathsf{rec}}` -/
  | recursor {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ı : Option Nat}
      {ρ ϱ : Multiplicity} {M : Target n} {Ns : TargetBranches n} {a b : Nat} {R₁ R₂ : List Nat}
      (h : Eval 𝒫 (ϖ * ρ) H₁ E M a H₂ R₁) (hr : EvalRec 𝒫 ϖ H₂ E ı ρ ϱ Ns a b H₃ R₂) :
      Eval 𝒫 ϖ H₁ E (.recursor ı ρ ϱ M Ns) b H₃ (R₁ ++ R₂)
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

/-- `𝒫; ϖ; H; E ⊢ rec^ı_ρ ℓ ◀ ϱ with N̄ ⇓ ℓ'; H'; 𝒯`: the recursor of the multiplicity `ρ`, of
the only case `ı` and of the requirement `ϱ` of the recursion of its block, with the branches `N̄`,
eliminates the constructor at the address `ℓ` by the branch of its case, or the value `↯` at this
address, when `ρ` is `0`, by the branch of the case `ı`.
The evaluation is stuck when the branch uses a field, by its cell and by the recursions on it, more
than the constructor allows, or assumes of a field or of the term of a level of the recursion more
ownership than the requirement of the field allows.
It is stuck on `↯` too when `ρ` is not `0`, or when the type of the term has no only case. -/
inductive EvalRec (𝒫 : Program) : {n : Nat} → Multiplicity → Heap → List Nat → Option Nat →
    Multiplicity → Multiplicity → TargetBranches n → Nat → Nat → Heap → List Nat → Prop where
  /-- A constructor, which gives its case, whatever the only case `ı`.
  The trial departs from this rule of the RFC, which has no only case.
  RFC: `\iota_\Downarrow` -/
  | iota {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ı : Option Nat}
      {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {a v : Nat} {i : Nat}
      {πs₀ ϱs₀ : List Multiplicity} {as : List Nat} {a' b : Nat}
      {πs κs : Fin a' → Multiplicity} {πs' : Fin b → Multiplicity}
      {ks : Fin b → RecursiveResult} {N : Target (n + (a' + b))} {rs : List Nat}
      {R₁ R₂ : List Nat}
      (h : H₁[a]? = some (.ctor i πs₀ ϱs₀ as)) (hN : Ns.get i = some ⟨a', b, πs, κs, πs', ks, N⟩)
      (ha : as.length = a')
      (hπ : ∀ l : Fin a', ∃ π₀, πs₀[(l : Nat)]? = some π₀ ∧
        ρ * π₀ ≤ πs l + ρ * recursionsAt (List.ofFn ks) (List.ofFn πs') l)
      (hκ : ∀ l : Fin a', ∃ π₀ ϱ₀, πs₀[(l : Nat)]? = some π₀ ∧ ϱs₀[(l : Nat)]? = some ϱ₀ ∧
        κs l ≤ ϱ₀ * (ρ * π₀))
      (hϱ : ∀ (j : Fin b) (l : Nat) (ı' : Option Nat), ks j = .field l ı' →
        ∃ π₀ ϱ₀, πs₀[l]? = some π₀ ∧ ϱs₀[l]? = some ϱ₀ ∧ ϱ ≤ ϱ₀ * (ρ * π₀))
      (hr : EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (List.ofFn ks) (List.ofFn πs') rs H₂ R₁)
      (hv : Eval 𝒫 ϖ (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs))
        ((List.range' H₂.length (as ++ rs).length).reverse ++ E) N v H₃ R₂) :
      EvalRec 𝒫 ϖ H₁ E ı ρ ϱ Ns a v H₃ (R₁ ++ R₂)
  /-- `↯`, for a recursor of the multiplicity `0` whose type has the only case `i`: the branch of
  this case, each of whose fields is the same `↯`.
  The branch uses no field at run time beyond the recursions on it, which recurse on `↯` again.
  The RFC has no such rule: its recursors of the multiplicity `0` run on the terms of skeletons. -/
  | iotaErased {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ϱ : Multiplicity}
      {Ns : TargetBranches n} {i a v : Nat} {a' b : Nat} {πs κs : Fin a' → Multiplicity}
      {πs' : Fin b → Multiplicity} {ks : Fin b → RecursiveResult} {N : Target (n + (a' + b))}
      {rs : List Nat} {R₁ R₂ : List Nat}
      (h : H₁[a]? = some .erased) (hN : Ns.get i = some ⟨a', b, πs, κs, πs', ks, N⟩)
      (hπ : ∀ l : Fin a', πs l = .zero)
      (hr : EvalResults 𝒫 ϖ H₁ E .zero ϱ Ns (List.replicate a' a) (List.ofFn ks) (List.ofFn πs')
        rs H₂ R₁)
      (hv : Eval 𝒫 ϖ
        (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (List.replicate a' a ++ rs))
        ((List.range' H₂.length (List.replicate a' a ++ rs).length).reverse ++ E) N v H₃ R₂) :
      EvalRec 𝒫 ϖ H₁ E (some i) .zero ϱ Ns a v H₃ (R₁ ++ R₂)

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
  /-- The recursor on the field at the position `j`, whose type has the only case `ı`, then the
  others.
  The trial departs from this rule of the RFC, which has no only case.
  RFC: `\mathsf{results}_\Downarrow.\mathsf{rec}` -/
  | recursor {ϖ : Multiplicity} {n : Nat} {H₁ H₂ H₃ : Heap} {E : List Nat} {ρ ϱ : Multiplicity}
      {Ns : TargetBranches n} {as : List Nat} {j a r : Nat} {ı : Option Nat}
      {ks : List RecursiveResult} {π : Multiplicity} {πs : List Multiplicity} {rs : List Nat}
      {R₁ R₂ : List Nat} (hj : as[j]? = some a) (h : EvalRec 𝒫 (ϖ * π) H₁ E ı ρ ϱ Ns a r H₂ R₁)
      (hs : EvalResults 𝒫 ϖ H₂ E ρ ϱ Ns as ks πs rs H₃ R₂) :
      EvalResults 𝒫 ϖ H₁ E ρ ϱ Ns as (.field j ı :: ks) (π :: πs) (r :: rs) H₃ (R₁ ++ R₂)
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

/-! ## Lengths

A run of positions, an unpacking and a run of the recursive results give one address for each
position, entry of the state or recursive result. -/

theorem EvalAll.length {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat} :
    {Ms : Targets n} → {as : List Nat} → {R : List Nat} → EvalAll P ϖ H E Ms as H' R →
      Ms.multiplicities.length = as.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hs => congrArg (· + 1) hs.length

theorem Unpack.length {H : Heap} : {k x : Nat} → {πs ϱs : List Multiplicity} → {ss : List Nat} →
    Unpack H k x πs ϱs ss → πs.length = ss.length
  | _, _, _, _, _, .zero _ => rfl
  | _, _, _, _, _, .pair _ hs => by simp [hs.length]

theorem EvalResults.length {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap}
    {E : List Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {as : List Nat} :
    {ks : List RecursiveResult} → {πs : List Multiplicity} → {rs : List Nat} → {R : List Nat} →
      EvalResults P ϖ H E ρ ϱ Ns as ks πs rs H' R → rs.length = ks.length ∧ πs.length = ks.length
  | _, _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, .erased hs | _, _, _, _, .recursor _ _ hs | _, _, _, _, .nested _ _ hs =>
    ⟨congrArg (· + 1) hs.length.1, congrArg (· + 1) hs.length.2⟩

/-! ## Renamings

The branches of a recursor or of a corecursor renamed, read at a position: the erasure copies the
branches of a recursor, renamed, under the arguments of the branches that a nested result builds. -/

theorem TargetBranches.get_rename {n m : Nat} (α : TargetRen n m) :
    (Ns : TargetBranches m) → (i : Nat) →
      (Ns.rename α).get i = (Ns.get i).map fun ⟨a, b, πs, κs, πs', ks, N⟩ =>
        ⟨a, b, πs, κs, πs', ks, N.rename (α.lift (a + b))⟩
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ _ _ _ Ns, i + 1 => TargetBranches.get_rename α Ns i

theorem TargetCorecBranches.get_rename {n m : Nat} (α : TargetRen n m) :
    (Ps : TargetCorecBranches m) → (i : Nat) →
      (Ps.rename α).get i = (Ps.get i).map fun ⟨o, b, c, πs, ϱs, πs', ϱs', ψ, ς, N⟩ =>
        (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, N.rename (α.lift (b + c))⟩)
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ _ _ _ _ _ _ Ps, i + 1 => TargetCorecBranches.get_rename α Ps i

/-! ## Determinism

Each judgment of the evaluation gives at most one value, heap and trace. -/

theorem Unpack.det {H : Heap} {k x : Nat} {πs₁ πs₂ ϱs₁ ϱs₂ : List Multiplicity}
    {ss₁ ss₂ : List Nat} :
    Unpack H k x πs₁ ϱs₁ ss₁ → Unpack H k x πs₂ ϱs₂ ss₂ → πs₁ = πs₂ ∧ ϱs₁ = ϱs₂ ∧ ss₁ = ss₂
  | .zero _, .zero _ => ⟨rfl, rfl, rfl⟩
  | .pair h hs, .pair h' hs' => by
    rw [h] at h'
    cases h'
    obtain ⟨rfl, rfl, rfl⟩ := Unpack.det hs hs'
    exact ⟨rfl, rfl, rfl⟩

mutual

theorem EvalResume.det {H H₁ H₂ : Heap} {n : Nat} {E : List Nat} {Ps : TargetCorecBranches n}
    {o : Resumption} {c : Nat} {ψ : ResultOwnership Multiplicity c} {w v₁ v₂ : Nat} :
    EvalResume H n E Ps o ψ w v₁ H₁ → EvalResume H n E Ps o ψ w v₂ H₂ → v₁ = v₂ ∧ H₁ = H₂
  | .rebind hE h, h₂ => by
    cases h₂ with
    | rebind hE' h' =>
      rw [h] at h'
      cases h'
      rw [hE] at hE'
      cases hE'
      exact ⟨rfl, rfl⟩
    | done ho => nomatch ho
  | h₁, .rebind hE' h' => by
    cases h₁ with
    | rebind hE h =>
      rw [h] at h'
      cases h'
      rw [hE] at hE'
      cases hE'
      exact ⟨rfl, rfl⟩
    | done ho => nomatch ho
  | .none, .none => ⟨rfl, rfl⟩
  | .none, .done ho _ _ _ | .done ho _ _ _, .none => nomatch ho
  | .codata, .codata => ⟨rfl, rfl⟩
  | .codata, .done ho _ _ _ | .done ho _ _ _, .codata => nomatch ho
  | .data _ _ _, .done ho _ _ _ | .done ho _ _ _, .data _ _ _
  | .dataErased _, .done ho _ _ _ | .done ho _ _ _, .dataErased _ => nomatch ho
  | .next h hs, .next h' hs' => by
    rw [h] at h'
    cases h'
    obtain ⟨rfl, rfl, rfl⟩ := Unpack.det hs hs'
    exact ⟨rfl, rfl⟩
  | .erased h, .erased h' => by
    rw [h] at h'
    cases h'
    exact ⟨rfl, rfl⟩
  | .next h _, .done _ h' _ _ | .done _ h _ _, .next h' _ | .erased h, .done _ h' _ _
  | .done _ h _ _, .erased h' => by
    rw [h] at h'
    cases h'
  | .done _ h _ _, .done _ h' _ _ => by
    rw [h] at h'
    cases h'
    exact ⟨rfl, rfl⟩
  | .data h hi hs, .data h' hi' hs' => by
    rw [h] at h'
    cases h'
    rw [hi] at hi'
    cases hi'
    obtain ⟨rfl, rfl⟩ := EvalResumeFields.det hs hs'
    exact ⟨rfl, rfl⟩
  | .dataErased _, .dataErased _ => ⟨rfl, rfl⟩
  | .data h _ _, .dataErased h' | .dataErased h, .data h' _ _ => by
    rw [h] at h'
    cases h'

theorem EvalResumeFields.det {H H₁ H₂ : Heap} {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {ks : ResumptionCtors} {fs : ResumptionFields}
    {as as₁ as₂ : List Nat} :
    EvalResumeFields H n E Ps ks fs as as₁ H₁ → EvalResumeFields H n E Ps ks fs as as₂ H₂ →
      as₁ = as₂ ∧ H₁ = H₂
  | .nil, .nil => ⟨rfl, rfl⟩
  | .cons h hs, .cons h' hs' => by
    obtain ⟨rfl, rfl⟩ := EvalResume.det h h'
    obtain ⟨rfl, rfl⟩ := EvalResumeFields.det hs hs'
    exact ⟨rfl, rfl⟩

end

mutual

/-- The evaluation is deterministic.
RFC: `\mathsf{det}_\Downarrow` -/
theorem Eval.det {P : Program} {ϖ : Multiplicity} {n : Nat} {H H₁ H₂ : Heap} {E : List Nat}
    {M : Target n} {a₁ a₂ : Nat} {R₁ R₂ : List Nat} (h₁ : Eval P ϖ H E M a₁ H₁ R₁)
    (h₂ : Eval P ϖ H E M a₂ H₂ R₂) :
    a₁ = a₂ ∧ H₁ = H₂ ∧ R₁ = R₂ :=
  match h₁, h₂ with
  | .var h hc, .var h' hc' => by
    rw [h] at h'
    cases h'
    rw [hc] at hc'
    cases hc'
    exact ⟨rfl, rfl, rfl⟩
  | .const h hM, .const h' hM' => by
    rw [h] at h'
    cases h'
    exact Eval.det hM hM'
  | .erased, .erased => ⟨rfl, rfl, rfl⟩
  | .ctor hs, .ctor hs' => by
    obtain ⟨rfl, rfl, rfl⟩ := EvalAll.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
  | .recursor h hr, .recursor h' hr' => by
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det h h'
    obtain ⟨rfl, rfl, rfl⟩ := EvalRec.det hr hr'
    exact ⟨rfl, rfl, rfl⟩
  | .obs h hs ho, .obs h' hs' ho' => by
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det h h'
    obtain ⟨rfl, rfl, rfl⟩ := EvalAll.det hs hs'
    obtain ⟨rfl, rfl, rfl⟩ := EvalObs.det ho ho'
    exact ⟨rfl, rfl, rfl⟩
  | .corec hs, .corec hs' => by
    obtain ⟨rfl, rfl, rfl⟩ := EvalAll.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
termination_by structural h₁

theorem EvalAll.det {P : Program} {ϖ : Multiplicity} {n : Nat} {H H₁ H₂ : Heap} {E : List Nat}
    {Ms : Targets n} {as₁ as₂ : List Nat} {R₁ R₂ : List Nat} (h₁ : EvalAll P ϖ H E Ms as₁ H₁ R₁)
    (h₂ : EvalAll P ϖ H E Ms as₂ H₂ R₂) : as₁ = as₂ ∧ H₁ = H₂ ∧ R₁ = R₂ :=
  match h₁, h₂ with
  | .nil, .nil => ⟨rfl, rfl, rfl⟩
  | .cons h hs, .cons h' hs' => by
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det h h'
    obtain ⟨rfl, rfl, rfl⟩ := EvalAll.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
termination_by structural h₁

theorem EvalRec.det {P : Program} {ϖ : Multiplicity} {n : Nat} {H H₁ H₂ : Heap} {E : List Nat}
    {ı : Option Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {a v₁ v₂ : Nat}
    {R₁ R₂ : List Nat} (h₁ : EvalRec P ϖ H E ı ρ ϱ Ns a v₁ H₁ R₁)
    (h₂ : EvalRec P ϖ H E ı ρ ϱ Ns a v₂ H₂ R₂) :
    v₁ = v₂ ∧ H₁ = H₂ ∧ R₁ = R₂ :=
  match h₁, h₂ with
  | .iota h hN _ _ _ _ hr hv, .iota h' hN' _ _ _ _ hr' hv' => by
    rw [h] at h'
    cases h'
    rw [hN] at hN'
    cases hN'
    obtain ⟨rfl, rfl, rfl⟩ := EvalResults.det hr hr'
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det hv hv'
    exact ⟨rfl, rfl, rfl⟩
  | .iotaErased _ hN _ hr hv, .iotaErased _ hN' _ hr' hv' => by
    rw [hN] at hN'
    cases hN'
    obtain ⟨rfl, rfl, rfl⟩ := EvalResults.det hr hr'
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det hv hv'
    exact ⟨rfl, rfl, rfl⟩
  | .iota h .., .iotaErased h' .. | .iotaErased h .., .iota h' .. => by
    rw [h] at h'
    cases h'
termination_by structural h₁

theorem EvalResults.det {P : Program} {ϖ : Multiplicity} {n : Nat} {H H₁ H₂ : Heap} {E : List Nat}
    {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {as : List Nat} {ks : List RecursiveResult}
    {πs' : List Multiplicity} {rs₁ rs₂ : List Nat} {R₁ R₂ : List Nat}
    (h₁ : EvalResults P ϖ H E ρ ϱ Ns as ks πs' rs₁ H₁ R₁)
    (h₂ : EvalResults P ϖ H E ρ ϱ Ns as ks πs' rs₂ H₂ R₂) : rs₁ = rs₂ ∧ H₁ = H₂ ∧ R₁ = R₂ :=
  match h₁, h₂ with
  | .nil, .nil => ⟨rfl, rfl, rfl⟩
  | .erased hs, .erased hs' => by
    obtain ⟨rfl, rfl, rfl⟩ := EvalResults.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
  | .recursor hj h hs, .recursor hj' h' hs' => by
    rw [hj] at hj'
    cases hj'
    obtain ⟨rfl, rfl, rfl⟩ := EvalRec.det h h'
    obtain ⟨rfl, rfl, rfl⟩ := EvalResults.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
  | .nested hl h hs, .nested hl' h' hs' => by
    rw [hl] at hl'
    cases hl'
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det h h'
    obtain ⟨rfl, rfl, rfl⟩ := EvalResults.det hs hs'
    exact ⟨rfl, rfl, rfl⟩
termination_by structural h₁

theorem EvalObs.det {P : Program} {ϖ : Multiplicity} {H H₁ H₂ : Heap} {a i c : Nat}
    {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity} {πs ϱs : List Multiplicity}
    {bs : List Nat} {v₁ v₂ : Nat} {R₁ R₂ : List Nat}
    (h₁ : EvalObs P ϖ H a i ψ ς πs ϱs bs v₁ H₁ R₁) (h₂ : EvalObs P ϖ H a i ψ ς πs ϱs bs v₂ H₂ R₂) :
    v₁ = v₂ ∧ H₁ = H₂ ∧ R₁ = R₂ :=
  match h₁, h₂ with
  | .beta h hP _ _ _ _ _ _ _ _ hw hr, .beta h' hP' _ _ _ _ _ _ _ _ hw' hr' => by
    rw [h] at h'
    cases h'
    rw [hP] at hP'
    cases hP'
    obtain ⟨rfl, rfl, rfl⟩ := Eval.det hw hw'
    obtain ⟨rfl, rfl⟩ := EvalResume.det hr hr'
    exact ⟨rfl, rfl, rfl⟩
  | .resumed h hk ho hr, .resumed h' hk' ho' hr' => by
    rw [h] at h'
    cases h'
    rw [hk] at hk'
    cases hk'
    obtain ⟨rfl, rfl, rfl⟩ := EvalObs.det ho ho'
    obtain ⟨rfl, rfl⟩ := EvalResume.det hr hr'
    exact ⟨rfl, rfl, rfl⟩
  | .beta h .., .resumed h' .. | .resumed h .., .beta h' .. => by
    rw [h] at h'
    cases h'
termination_by structural h₁

end

end Sic.Core
