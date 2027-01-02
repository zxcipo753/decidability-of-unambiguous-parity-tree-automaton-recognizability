module
public import UPTA.Words

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

namespace Reader
def nondet [Fintype Q] [DecidableEq Q] (init : Q) (step : Q → S → Q → Bool)
    (color : Q → ℕ) (n : ℕ) (bound : ∀ q, color q < n) :
    Reader S (fun w => ∃ v : ℕ → Q, v 0 = init ∧
      (∀ i, step (v i) (w i) (v (i+1)) = true) ∧ Wins (color ∘ v)) := by
  let F : Choices S Q n := ⟨init,fun q s r c => decide (color q = c.val) && step q s r⟩
  apply compile F
  intro w
  constructor
  · rintro ⟨u,c,e,h,g⟩
    simp only [F,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨u,e,fun i => (h i).2,by simpa only [comp_def,fun i => (h i).1] using g⟩
  rintro ⟨u,e,h,g⟩
  exact ⟨u,fun i => ⟨_,bound (u i)⟩,e,fun i => by simp [F,h],g⟩

variable {L : (ℕ → S) → Prop}

def somewhere (A : Reader S L) : Reader S (fun w => ∃ i, L (shift w i)) := by
  let col : Option A.State → ℕ := fun x => match x with
    | none => 1
    | some q => A.color q
  let step := fun (x : Option A.State) (s : S) (y : Option A.State) =>
    decide ((x = none ∧ y = none) ∨ y = some (A.step (x.getD A.start) s))
  let F := nondet none step col (A.bound+2) (by
    rintro (_|q)
    · exact Nat.succ_lt_succ (Nat.succ_pos _)
    exact (A.cap q).trans (by omega))
  apply F.relabel
  intro w
  simp only [step,decide_eq_true_eq]
  constructor
  · rintro ⟨v,ini,h,g⟩
    have hn : ∃ n, v (n+1) ≠ none := by
      by_contra no
      push Not at no
      have : 1 % 2 = 0 := (win_const (p := col ∘ v) 1 1 (by
        rintro (_|i) hi;omega
        rw [comp_apply,no])).mp g
      contradiction
    classical
    let n := Nat.find hn
    let u := history A.start A.step (shift w n)
    have start : v n = none := by
      cases e : n with
      | zero => exact ini
      | succ j => exact not_not.mp (Nat.find_min hn (m := j) (by change j < n;omega))
    have run (i) : v (n+i+1) = some (u (i+1)) := by
      induction i with
      | zero =>
        have e := (h n).resolve_left (fun k => Nat.find_spec hn k.2)
        rw [start] at e
        exact e
      | succ j ih =>
        have e := h (n+j+1)
        rw [ih] at e
        exact e.resolve_left (fun k => by cases k.1)
    refine ⟨n,(A.exactRun _ u rfl (fun _ => rfl)).mp ?_⟩
    have a : Wins (fun i => A.color (u (i+1))) := by
      apply (wins_tail (p := col ∘ v) (n+1) ?_).mp g
      intro i hi
      have t := run (i-(n+1))
      rw [show n+(i-(n+1))+1 = i by omega] at t
      rw [comp_apply,t]
    exact (wins_tail (q := fun i => A.color (u (i+1))) 1
      (fun i hi => by rw [Nat.sub_add_cancel hi];rfl)).mpr a
  rintro ⟨n,h⟩
  let u := history A.start A.step (shift w n)
  let v := fun i => if i ≤ n then none else some (u (i-n))
  refine ⟨v,by simp [v],fun i => ?_,?_⟩
  · rcases lt_trichotomy i n with lt|rfl|gt
    · exact Or.inl ⟨ite_eq_left lt.le,ite_eq_left lt⟩
    · right; simp only [v,ite_eq_left le_rfl,ite_eq_right (Nat.not_succ_le_self _),
        Nat.add_sub_cancel_left];rfl
    right
    have e : u (i+1-n) = A.step (u (i-n)) (w i) := by
      rw [show i+1-n = i-n+1 by omega]
      change A.step (u (i-n)) (w (n+(i-n))) = _
      rw [Nat.add_sub_of_le gt.le]
    simp only [v,ite_eq_right (by omega : ¬i+1 ≤ n),ite_eq_right (by omega : ¬i ≤ n),e]
    rfl
  have ok := (A.exactRun (shift w n) u rfl (fun _ => rfl)).mpr h
  have a : Wins (fun i => A.color (u (i+1))) := (wins_tail (p := A.color ∘ u) 1
      (fun i hi => by rw [Nat.sub_add_cancel hi];rfl)).mp ok
  apply (wins_tail (q := fun i => A.color (u (i+1))) (n+1) ?_).mpr a
  intro i hi
  simp only [comp_apply,v,ite_eq_right (by omega : ¬i ≤ n),show i-(n+1)+1 = i-n by omega]
  rfl

end Reader
end UPTA

