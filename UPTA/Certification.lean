module
public import UPTA.Correct

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

-- Annotate each letter by the states of two putative runs.
abbrev Twin (S Q : Type) := S × Q × Q

def twins [DecidableEq Q] {h} (A : Program Bool S Q h) :
    Plan (Twin S Q) (Q × Q) (Q × Q) :=
  ⟨(A.aut.start,A.aut.start),fun p a l =>
    decide (p = a.2) && (intersectPlan A A).legal p a.1 l,fun p _ _ _ => p⟩

def twinsAgree (S Q : Type) [DecidableEq Q] : Program Bool (Twin S Q) Unit 1 :=
  ⟨⟨(),fun _ => 0,fun _ a _ => a.2.1 = a.2.2⟩,fun _ a _ => decide (a.2.1 = a.2.2),
    fun _ _ _ => decide_eq_true_iff ..,fun _ => Nat.lt_succ_self _⟩

variable [Fintype Q] [DecidableEq Q] {h : ℕ} (A : Program Bool S Q h)

theorem twin_iff (t : Tree (Twin S Q)) :
    Lang ((twins A).machine (jointTest A A)).aut t ↔
    (Run A.aut (Prod.fst ∘ t) (fun v => (t v).2.1) ∧
      AllWin (A.aut.color ∘ fun v => (t v).2.1)) ∧
    (Run A.aut (Prod.fst ∘ t) (fun v => (t v).2.2) ∧
      AllWin (A.aut.color ∘ fun v => (t v).2.2)) := by
  rw [Plan.language]
  apply Iff.trans _ (joint_valid A A (Prod.fst ∘ t) (Prod.snd ∘ t))
  constructor
  · rintro ⟨r,e,g,w⟩
    have eq : r = Prod.snd ∘ t := funext fun v =>
      of_decide_eq_true (Bool.and_eq_true_iff.mp (g v)).1
    subst r
    exact ⟨e,fun v => (Bool.and_eq_true_iff.mp (g v)).2,w⟩
  rintro ⟨e,g,w⟩
  exact ⟨Prod.snd ∘ t,e,fun v => Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,g v⟩,w⟩

omit [Fintype Q] in
theorem agree_iff (t : Tree (Twin S Q)) :
    Lang (twinsAgree S Q).aut t ↔ ∀ v, (t v).2.1 = (t v).2.2 := by
  constructor
  · exact fun ⟨_,r,_⟩ => r.2
  intro h
  exact ⟨fun _ => (),⟨rfl,h⟩,fun _ _ => (Reader.win_const 0 0 (fun _ _ => rfl)).mpr rfl⟩

variable [Fintype S]

def checkUnique :=
  included ((twins A).machine (jointTest A A)) (twinsAgree S Q)

theorem check_unique_iff : checkUnique A = true ↔ UAut A.aut := by
  rw [checkUnique,inclusion_iff]
  constructor
  · intro ok t r s i j g f
    let u := fun v => (t v,r v,s v)
    exact funext ((agree_iff u).mp (ok u ((twin_iff A u).mpr
      ⟨⟨⟨i,g.1⟩,g.2⟩,⟨j,f.1⟩,f.2⟩)))
  intro un t k
  obtain ⟨⟨a,w⟩,b,v⟩ := (twin_iff A t).mp k
  exact (agree_iff t).mpr (congrFun (un a.1 b.1 ⟨a.2,w⟩ ⟨b.2,v⟩))

end UPTA

