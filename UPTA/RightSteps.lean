module
public import UPTA.Erasure

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Budget

def rights (v : Addr) := v.count true
@[simp] theorem zero : rights [] = 0 := rfl
@[simp] theorem left (v : Addr) : rights (false::v) = rights v := by simp [rights]
@[simp] theorem right (v : Addr) : rights (true::v) = rights v+1 := by simp [rights]
@[simp] theorem end_left (v : Addr) : rights (v ++ [false]) = rights v := by
  simp [rights,List.count_append]
@[simp] theorem end_right (v : Addr) : rights (v ++ [true]) = rights v+1 := by
  simp [rights,List.count_append]

def Has (t : Tree Bool) (j : ℕ) := ∃ v, t v = true ∧ rights v ≤ j
def F (k : ℕ) : Set Bits := {d | ∀ n, rights (nodes d n) ≤ k}

theorem rights_mono (d : Bits) : Monotone (fun n => rights (nodes d n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [nodes];cases d n <;> simp

theorem tail_false (d : Bits) (k) (h : d ∈ F k) {n} (full : rights (nodes d n) = k)
    (j) (a : n ≤ j) : d j = false := by
  have cap := h (j+1)
  have le : rights (nodes d n) ≤ rights (nodes d j) := rights_mono d a
  by_contra no
  rw [nodes,Bool.eq_true_of_not_eq_false no,right] at cap
  omega

theorem force_eq {k} {d e : Bits} (a : d ∈ F k) (b : e ∈ F k)
    {n} (full : rights (nodes d n) = k) (eq : nodes e n = nodes d n) : e = d := by
  funext j
  rcases lt_or_ge j n with lt|ge
  · exact prefix_bits lt eq
  rw [tail_false _ _ a full j ge,tail_false _ _ b (eq.symm ▸ full : rights (nodes e n) = k) j ge]

theorem no_more {d : Bits} {k} (h : d ∈ derivative (F k)) (n) :
    rights (nodes d n) < k := by
  refine lt_of_le_of_ne (h.1 n) (fun e => ?_)
  obtain ⟨u,g,a,b⟩ := h.2 n
  exact b (force_eq h.1 g e a)

theorem derivative_F (k : ℕ) : derivative (F (k+1)) = F k := by
  ext d
  constructor
  · exact fun h i => Nat.le_of_lt_succ (no_more h i)
  intro h
  refine ⟨fun i => (h i).trans (Nat.le_succ _),fun n => ?_⟩
  let e := fun i => if i < n then d i else if i = n then !d i else false
  have same (j) (le : j ≤ n) : nodes e j = nodes d j := by
    induction j with
    | zero => rfl
    | succ i ih => rw [nodes,nodes,ih (by omega),show e i = d i from ite_eq_left le]
  have bound (j) : rights (nodes e j) ≤ k+1 := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [nodes]
      by_cases a : i ≤ n
      · rw [same i a];cases e i <;> simp only [left,right] <;> have := h i <;> omega
      rw [show e i = false by simp [e,show ¬i < n by omega,show i ≠ n by omega],left];exact ih
  exact ⟨e,bound,same _ le_rfl,fun a => by have := congrFun a n; simp [e] at this⟩

theorem derivative_formula (k n : ℕ) : derive (F (k+n)) n = F k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [derive,show k+(n+1) = k+1+n by omega,ih,derivative_F]

theorem F_lower (k) : (derive (F k) k).Nonempty := by
  have e := derivative_formula 0 k
  rw [Nat.zero_add] at e
  rw [e]
  refine ⟨fun _ => false,fun i => Nat.le_of_eq ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => rw [nodes,left,ih]

theorem F_upper (k) : derive (F k) (k+1) = ∅ := by
  have e := derivative_formula 0 k
  rw [Nat.zero_add] at e
  rw [derive,e]
  exact eq_empty_of_forall_notMem (fun _ h => Nat.not_lt_zero _ (no_more h 0))

def hard (k : ℕ) : Tree Bool := fun v => decide (k < rights v)

theorem hard_regular (k) : Regular (hard k) := by
  let g : Fin (k+2) → Tree Bool := fun i v => decide (k < rights v + i.val)
  refine (finite_range g).subset ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨⟨min (rights v) (k+1),by omega⟩,funext fun u => ?_⟩
  simp only [g,cone,hard,rights,List.count_append]
  congr 1
  exact propext (by omega)

theorem hard_zero (k) : B₀ (hard k) = F k := by
  ext d
  simp [B₀,branches,hard,F]

theorem lower (t : Tree Bool) (k) (h : ¬Has t k) : (derive (B₀ t) k).Nonempty := by
  refine (F_lower k).mono (derive_mono ?_ k)
  intro d g i
  exact Bool.eq_false_iff.mpr (fun e => h ⟨_,e,g i⟩)

theorem hard_reject (k) : ¬ Has (hard k) k := by
  rintro ⟨v,e,b⟩
  exact (Nat.not_lt_of_le b) (of_decide_eq_true e)

end Budget
end UPTA

