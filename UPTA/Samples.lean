module
public import UPTA.Executable

@[expose] public section
namespace UPTA.Samples

open Parity Parity.Effective

-- A one-state recognizer of trees all of whose letters are 1.
def exampleInput : Input 2 1 := ⟨0,fun _ => 0,fun _ a _ _ => a == 1⟩

-- A nondeterministic row table for testing the functional-row shortcut.
def twoRows : Input 1 2 := ⟨0,fun _ => 0,fun _ _ x y => x == y⟩

def markedOnly : Program Bool Bool (Fin 1) 1 where
  aut := ⟨0,fun _ => 0,fun _ a _ => a = true⟩
  test _ a _ := a
  correct _ _ _ := Iff.rfl
  bound _ := Nat.zero_lt_one

theorem singleState : Statewise markedOnly.aut := by
  intro _ _ _ _ _ _ _ _
  exact Subsingleton.elim _ _

end UPTA.Samples
