module

public import Sic.Core.Lifting
import Sic.Core.Lifting.Substitution

/-!
# Liftings That Agree on the Positions of a Type

This module states that the lifting of a type reads the motives of the types of the block at the
positions of its nesting only: two liftings that give the same renaming, the same motives of the
variables and the same motives at the names that a nesting holds lift a type of this nesting
alike.
The branches of the corecursor of a lifting are thus the recursive results of the observations in a
lifting that gives one more name a motive, the lifting itself, which only the positions of this
name read.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-- The liftings `ρ` and `ρ'` give the same renaming, the same motives of the variables, and the
same motives at the names that `P` holds of. -/
structure Lifting.AgreesOn {Γ' Γ : Scope} (P : Name → Prop) (ρ ρ' : Lifting k Γ' Γ) : Prop where
  /-- The renamings are the same. -/
  ren : @Lifting.ren _ _ _ ρ' = @Lifting.ren _ _ _ ρ
  /-- The motives of the variables are the same. -/
  motive : ∀ {a} (x : Var Γ a), ρ'.motive x = ρ.motive x
  /-- The motives at the names that `P` holds of are the same. -/
  block : ∀ E, P E → ρ'.block E = ρ.block E

namespace Lifting.AgreesOn

variable {Γ' Γ : Scope} {P : Name → Prop} {ρ ρ' : Lifting k Γ' Γ}

theorem symm (h : Lifting.AgreesOn P ρ ρ') : Lifting.AgreesOn P ρ' ρ :=
  ⟨h.ren.symm, fun x => (h.motive x).symm, fun E hE => (h.block E hE).symm⟩

theorem mono {Q : Name → Prop} (h : Lifting.AgreesOn P ρ ρ') (hQ : ∀ E, Q E → P E) :
    Lifting.AgreesOn Q ρ ρ' :=
  ⟨h.ren, h.motive, fun E hE => h.block E (hQ E hE)⟩

theorem lift {e : Scope.Entry} (h : Lifting.AgreesOn P ρ ρ') :
    Lifting.AgreesOn P (ρ.lift (e := e)) ρ'.lift where
  ren := congrArg (fun α : Ren Γ' Γ => @Ren.lift _ _ e α) h.ren
  motive := fun x =>
    match x with
    | .zero => rfl
    | .succ x => congrArg (Option.map _) (h.motive x)
  block := fun E hE => congrArg (Option.map _) (h.block E hE)

theorem liftN : (n : Nat) → {Γ' Γ : Scope} → {ρ ρ' : Lifting k Γ' Γ} →
    Lifting.AgreesOn P ρ ρ' → Lifting.AgreesOn P (ρ.liftN n) (ρ'.liftN n)
  | 0, _, _, _, _, h => h
  | n + 1, Γ', Γ, _, _, h => liftN (Γ' := .var :: Γ') (Γ := .var :: Γ) n h.lift

theorem weaken {e : Scope.Entry} (h : Lifting.AgreesOn P ρ ρ') :
    Lifting.AgreesOn P (ρ.weaken (e := e)) ρ'.weaken where
  ren := congrArg (fun (α : Ren Γ' Γ) => (fun {_} x => .succ (α x) : Ren (e :: Γ') Γ)) h.ren
  motive := fun x => congrArg (Option.map _) (h.motive x)
  block := fun E hE => congrArg (Option.map _) (h.block E hE)

theorem avoidsLifted {A : Term k Γ} (h : Lifting.AgreesOn P ρ ρ') (hA : A.AvoidsLifted ρ) :
    A.AvoidsLifted ρ' := fun x hx => hA x (h.motive x ▸ hx)

theorem args_avoidsLifted {ps : List Parameter} {as : Args k Γ ps} (h : Lifting.AgreesOn P ρ ρ')
    (has : as.AvoidsLifted ρ) : as.AvoidsLifted ρ' := fun x hx => has x (h.motive x ▸ hx)

theorem args_rename {ps : List Parameter} (h : Lifting.AgreesOn P ρ ρ') (as : Args k Γ ps) :
    as.rename ρ'.ren = as.rename ρ.ren :=
  congrArg (fun α : Ren Γ' Γ => as.rename α) h.ren

theorem rename_liftN (h : Lifting.AgreesOn P ρ ρ') (n : Nat) (B : Term k (Γ.extend n)) :
    B.rename (Ren.liftN n ρ'.ren) = B.rename (Ren.liftN n ρ.ren) :=
  congrArg (fun α : Ren Γ' Γ => B.rename (Ren.liftN n α)) h.ren

end Lifting.AgreesOn

/-- The nestings of the uniform arguments of an instance hold what its nesting holds. -/
theorem Nest.Holds.of_args {α : Type} {a : α} {n : Nest α} {μ : Nest α} {m : Nat}
    (hμ : μ ∈ n.args.drop m) (h : μ.Holds a) : n.Holds a := by
  cases n with
  | plain => simp [Nest.args] at hμ
  | direct => simp [Nest.args] at hμ
  | inst ns => exact .inst (List.mem_of_mem_drop hμ) h

theorem Nest.mem_of_headD {α : Type} {a : α} {ns : List (Nest α)} (h : (ns.headD .plain).Holds a) :
    ns.headD .plain ∈ ns := by
  cases ns with
  | nil => cases h
  | cons => exact .head _

mutual

/-- Liftings that agree on the positions of a type lift it alike. -/
theorem Term.Lifts.agree {P : Name → Prop} :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {n : Nest Name} → {e : Term k Γ'} → {A : Term k Γ} →
      {A' : Term k Γ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
      (∀ E, n.Holds E → P E) → ∀ {ρ' : Lifting k Γ' Γ}, Lifting.AgreesOn P ρ ρ' →
        Term.Lifts sig v ρ' n e A A' m
  | _, _, _, _, _, _, _, _, .var hx hts, _, _, h => by
    rw [← h.args_rename]
    exact .var ((h.motive _).trans hx) (h.args_avoidsLifted hts)
  | _, _, _, _, _, _, _, _, .block hE, hP, _, h => by
    rw [← h.args_rename]
    exact .block ((h.block _ (hP _ .direct)).trans hE)
  | _, _, _, _, _, _, _, _, .inst hdecl hD hn hI hνs hasu has hv hvn hS hq hL hπ, hP, _, h => by
    have has' := has.agree (fun μ hμ E hE => hP E (.of_args (hνs ▸ hμ) hE)) h
    rw [← h.args_rename]
    exact .inst hdecl hD hn hI hνs hasu has' (h.args_avoidsLifted hv) hvn hS hq hL
      (hπ.inst_congr _ _ _ fun _ => rfl)
termination_by structural _ _ _ _ _ _ _ _ h => h

theorem InstanceArgs.Lifts.agree {P : Name → Prop} :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
      (∀ μ ∈ ns, ∀ E, μ.Holds E → P E) → ∀ {ρ' : Lifting k Γ' Γ}, Lifting.AgreesOn P ρ ρ' →
        InstanceArgs.Lifts sig v ρ' ns as S ms as'
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, _, _, _, _, _, .lifted (a := a) (B := B) has hB, hP, _, h => by
    rw [← h.rename_liftN]
    exact .lifted (has.agree (fun μ hμ => hP μ (List.mem_of_mem_tail hμ)) h)
      (hB.agree (fun E hE => hP _ (Nest.mem_of_headD hE) E hE) (h.liftN _).weaken)
  | _, _, _, _, _, _, _, _, _, _, .absent (a := a) (B := B) has hB hn, hP, _, h => by
    rw [← h.rename_liftN]
    exact .absent (has.agree (fun μ hμ => hP μ (List.mem_of_mem_tail hμ)) h)
      ((h.liftN _).avoidsLifted hB) hn
termination_by structural _ _ _ _ _ _ _ _ _ _ h => h

end

end Sic.Core
