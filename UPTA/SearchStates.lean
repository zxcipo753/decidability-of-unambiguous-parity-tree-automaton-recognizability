module
public import UPTA.RightSteps
public import UPTA.Monitor

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Budget
abbrev Level (k : ℕ) := Fin (k+1)
abbrev State (k : ℕ) := Bool × Level k
variable {k : ℕ}

def prev (j : Level k) : Level k := ⟨j.val-1,by omega⟩
def seek (j : Level k) : State k := (true,j)
def ban (j : Level k) : State k := (false,j)
def free (k) : State k := ban 0

def row (p : State k) (a : Bool) (l : Bool → State k) :=
  if p.1 then
    if a then l = fun _ => free k
    else l = pair (seek p.2) (ban p.2) ∨
      (0 < p.2.val ∧ l = pair (free k) (seek (prev p.2)))
  else (a = false ∨ p.2.val = 0) ∧ l = pair (ban p.2) (ban (prev p.2))

def aut (k) : Aut Bool (State k) where
  start := seek (Fin.last k)
  color p := if p.1 then 1 else 0
  edge := row

def Avoid (t : Tree Bool) (j : ℕ) := ∀ w, t w = true → j ≤ rights w

def Holds (p : State k) (t : Tree Bool) :=
  if p.1 then Has t p.2.val else Avoid t p.2.val

variable {t : Tree Bool} {r : Tree (State k)}

theorem absence (g : Success (aut k) t r) {j} (e : r [] = ban j) : Avoid t j.val := by
  intro v
  induction v using List.reverseRecOn generalizing j t r with
  | nil =>
    intro mark
    have a := g.1 []
    rw [e] at a
    have z : t [] = false ∨ j.val = 0 := a.1
    rw [mark] at z;exact (z.resolve_left (by decide)).le
  | append_singleton u d ih =>
    intro m
    have a := g.1 []
    rw [e] at a
    have eq : children r [] = pair (ban j) (ban (prev j)) := a.2
    cases d
    · rw [end_left]; exact ih (g.below [false]) (congrFun eq false) m
    rw [end_right]
    have b := ih (j := prev j) (g.below [true]) (congrFun eq true) m
    change j.val-1 ≤ rights u at b
    omega

theorem has_eq (t : Tree Bool) (j : ℕ) : Has t j ↔
    t [] = true ∨ Has (cone t [false]) j ∨ ¬Avoid (cone t [true]) j := by
  constructor
  · rintro ⟨v,m,b⟩
    induction v using List.reverseRecOn with
    | nil => exact Or.inl m
    | append_singleton u d _ =>
      cases d with
      | false => rw [end_left] at b; exact Or.inr (Or.inl ⟨u,m,b⟩)
      | true => rw [end_right] at b; exact Or.inr (Or.inr (fun e => by have := e u m;omega))
  rintro (m|⟨v,a,b⟩|n)
  · exact ⟨[],m,Nat.zero_le _⟩
  · exact ⟨v ++ [false],a,by rw [end_left];exact b⟩
  unfold Avoid at n
  push Not at n
  obtain ⟨v,a,b⟩ := n
  exact ⟨v ++ [true],a,by rw [end_right];exact b⟩

theorem failure_step (g : Success (aut k) t r) {v} (bad : ¬Holds (r v) (cone t v)) :
    (r v).1 = true ∧ ∃ d, ¬Holds (r (d::v)) (cone t (d::v)) := by
  have rowAt := g.1 v
  have absent (j : Level k) (e : r v = ban j) : Avoid (cone t v) j.val :=
    absence (g.below v) e
  generalize h : r v = q at bad rowAt
  rcases q with ⟨(_|_),j⟩
  · exact (bad (absent _ h)).elim
  refine ⟨rfl,?_⟩
  change ¬Has _ j.val at bad
  rw [has_eq,cone_nil,subcone,subcone] at bad
  cases m : t v with
  | true => exact (bad (Or.inl m)).elim
  | false =>
    rw [m] at rowAt
    rcases rowAt with a|⟨pos,a⟩
    · exact ⟨false,fun z => bad (Or.inr (Or.inl (by rw [congrFun a false] at z; exact z)))⟩
    refine ⟨true,fun z => bad (Or.inr (Or.inr ?_))⟩
    rw [congrFun a true] at z
    change Has _ (j.val-1) at z
    obtain ⟨w,k,e⟩ := z
    intro b
    have := b w k
    change 0 < j.val at pos
    omega

theorem sound (g : Success (aut k) t r) (v) : Holds (r v) (cone t v) := by
  by_contra h
  let V := {u // ¬Holds (r u) (cone t u)}
  choose d hd using fun u : V => (failure_step g u.property).2
  let z : ℕ → V := Nat.rec ⟨v,h⟩ (fun _ u => ⟨d u::u.val,hd u⟩)
  have w := chain_win g.2 (u := fun i => (z i).val) (fun i => ⟨d (z i),rfl⟩)
  have e := (Reader.win_const (p := fun i => (aut k).color (r (z i).val)) 1 0
    (fun i _ => by simp only [aut,(failure_step g (z i).property).1,ite_true])).mp w
  contradiction

open Classical in
noncomputable def policy (t : Tree Bool) (p : State k) : Bool → State k :=
  if p.1 then
    if t [] then fun _ => free k
    else if Avoid (cone t [true]) p.2.val then pair (seek p.2) (ban p.2)
         else pair (free k) (seek (prev p.2))
  else pair (ban p.2) (ban (prev p.2))

theorem forced (g : Success (aut k) t r) (v) :
    children r v = policy (cone t v) (r v) := by
  have e := g.1 v
  generalize m : r v = p at e ⊢
  rcases p with ⟨(_|_),j⟩
  · exact e.2
  unfold policy
  rw [ite_eq_left (by rfl : (true,j).1 = true)]
  by_cases h : t v = false
  · rw [h] at e
    rw [ite_eq_right (show ¬cone t v [] = true by rw [cone_nil,h];decide)]
    rcases e with a|⟨pos,a⟩
    · have b : Avoid (cone t (true::v)) j.val :=
        absence (g.below (true::v)) (j := j) (congrFun a true)
      have c : Avoid (cone (cone t v) [true]) (true,j).2.val := by rw [subcone];exact b
      rw [ite_eq_left c];exact a
    have b : ¬Avoid (cone t (true::v)) j.val := by
      have u := sound g (true::v)
      rw [congrFun a true] at u
      change Has _ (j.val-1) at u
      obtain ⟨w,hw,k⟩ := u
      intro z
      have := z w hw
      change 0 < j.val at pos
      omega
    have c : ¬Avoid (cone (cone t v) [true]) (true,j).2.val := by rw [subcone];exact b
    rw [ite_eq_right c];exact a
  · have a := Bool.eq_true_of_not_eq_false h
    rw [a] at e
    rw [ite_eq_left (show cone t v [] = true from a)]
    exact e

theorem unambiguous (k) : Statewise (aut k) := by
  intro q t r s a b g h
  funext v
  induction v with
  | nil => exact a.trans b.symm
  | cons d v ih =>
    have e := forced g v
    rw [ih,← forced h v] at e;exact congrFun e d

end Budget
end UPTA

