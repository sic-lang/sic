module

public import Sic.Core.Evaluation
import Sic.Core.Evaluation.Heap

/-!
# Recursions on the Erased Value

This module proves that whether a recursive result of a recursor on `↯` is computed depends only on
the branch that the recursor runs: the evaluation computes each result that the branch keeps, by the
recursor on `↯` again, whatever the heap, the environment and the use of the result.
A run of a recursor on `↯` therefore unfolds the branches along every path of the results that they
keep, and the paths of a run that ends are finite.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The recursor of the branches `Ns` unfolds the only case `ı` on `↯` along finite paths: the case
is that of a branch, and the recursor unfolds likewise the only case of each recursive field whose
result this branch keeps. -/
inductive TargetBranches.Unfolds {n : Nat} (Ns : TargetBranches n) : Option Nat → Prop where
  /-- The branch of the case, and the results that it keeps. -/
  | intro {i a b : Nat} {πs κs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity}
      {ks : Fin b → RecursiveResult} {N : Target (n + (a + b))}
      (hN : Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩)
      (h : ∀ j l ı, ks j = .field l ı → Ns.Unfolds ı) : Ns.Unfolds (some i)

mutual

/-- A run of a recursor on `↯` unfolds the branches along finite paths. -/
theorem EvalRec.unfolds {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap} {E : List Nat}
    {ı : Option Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {a v : Nat} {R : List Nat}
    (h : EvalRec P ϖ H E ı ρ ϱ Ns a v H' R) (ha : H[a]? = some .erased) : Ns.Unfolds ı :=
  match h with
  | .iota h' .. => by
    rw [h'] at ha
    cases ha
  | .iotaErased _ hN _ hr _ =>
    .intro hN fun j l _ hk => hr.unfolds
      (fun l' a' ha' => (List.mem_replicate.1 (List.mem_of_getElem? ha')).2 ▸ ha) (l := l)
      (List.mem_ofFn.2 ⟨j, hk⟩)
termination_by structural h

/-- Each recursive result that a branch keeps is computed, by a recursor that unfolds the branches
along finite paths when its fields are `↯`. -/
theorem EvalResults.unfolds {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap}
    {E : List Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n} {as : List Nat}
    {ks : List RecursiveResult} {πs : List Multiplicity} {rs : List Nat} {R : List Nat}
    (h : EvalResults P ϖ H E ρ ϱ Ns as ks πs rs H' R)
    (has : ∀ l a : Nat, as[l]? = some a → H[a]? = some .erased) {l : Nat} {ı : Option Nat}
    (hk : .field l ı ∈ ks) : Ns.Unfolds ı :=
  match h with
  | .nil => nomatch hk
  | .erased hs => by
    rcases List.mem_cons.1 hk with he | hk
    · cases he
    · exact hs.unfolds (fun l a h => Heap.Extends.getElem? (List.prefix_append _ _) (has l a h)) hk
  | .recursor hj h hs => by
    have h₁ := h.unfolds (has _ _ hj)
    rcases List.mem_cons.1 hk with he | hk
    · cases he
      exact h₁
    · exact hs.unfolds (fun l a h' => h.extends.getElem? (has l a h')) hk
  | .nested _ h hs => by
    rcases List.mem_cons.1 hk with he | hk
    · cases he
    · exact hs.unfolds (fun l a h' => h.extends.getElem?
        (Heap.Extends.getElem? (List.prefix_append _ _) (has l a h'))) hk
termination_by structural h

end

end Sic.Core
