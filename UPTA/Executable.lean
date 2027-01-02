module
public import UPTA.Witnesses

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

variable {m n : ℕ}

-- Keep all data needed to run the output machine, including its state
-- enumeration and the computed priority bound.
structure Output (m : ℕ) where
  State : Type
  [finite : Fintype State]
  [deq : DecidableEq State]
  ceiling : ℕ
  machine : Program Bool (Fin m) State ceiling

attribute [instance] Output.finite Output.deq

def functional (B : Input m n) :=
  decide (∀ q a x y u v, B.row q a x y = true → B.row q a u v = true → x = u ∧ y = v)

theorem deterministic (B : Input m n) (h : functional B = true) : Statewise B.program.aut := by
  intro q t r s a b g k
  have unique := of_decide_eq_true h
  funext v
  induction v with
  | nil => exact a.trans b.symm
  | cons d v ih =>
    have row := g.1 v
    rw [ih] at row
    have e := unique _ _ _ _ _ _ row (k.1 v)
    cases d
    · exact e.1
    exact e.2

def present (B : Input m n) : Option (Output m) :=
  if functional B then some ⟨_,_,B.program⟩ else
    (solve B).map fun A => ⟨_,_,A⟩

theorem present_iff (B : Input m n) :
    ((present B).isSome = true ↔ Unamb (Lang B.program.aut)) ∧
    ∀ U, present B = some U →
      UAut U.machine.aut ∧ Lang U.machine.aut = Lang B.program.aut := by
  unfold present
  split
  · rename_i h
    have u := deterministic B h B.start
    exact ⟨iff_of_true rfl ⟨_,inferInstance,_,u,rfl⟩,
      fun _ e => Option.some.inj e ▸ ⟨u,rfl⟩⟩
  have spec := recognizability B
  refine ⟨by simpa only [Option.isSome_map] using spec.1,?_⟩
  intro U e
  obtain ⟨A,r,rfl⟩ := Option.map_eq_some_iff.mp e
  exact spec.2 _ r

end UPTA
