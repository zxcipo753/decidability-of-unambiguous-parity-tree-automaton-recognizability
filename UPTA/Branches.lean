module
public import UPTA.Membership
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def branches (T : Set Addr) : Set Bits := {d | ∀ i, nodes d i ∈ T}
def B₀ (t : Tree Bool) := branches {v | t v = false}
def Thin (t : Tree Bool) := (B₀ t).Countable

def derivative (F : Set Bits) : Set Bits :=
  {d | d ∈ F ∧ ∀ n, ∃ e ∈ F, nodes e n = nodes d n ∧ e ≠ d}

def derive (F : Set Bits) : ℕ → Set Bits
  | 0 => F
  | n+1 => derivative (derive F n)

def RankLE (t : Tree Bool) (n : ℕ) := derive (B₀ t) n = ∅

theorem derive_mono {F G : Set Bits} (s : F ⊆ G) (n) : derive F n ⊆ derive G n := by
  induction n with
  | zero => exact s
  | succ i ih =>
    rintro d ⟨a,b⟩
    exact ⟨ih a,fun n => by obtain ⟨e,h,v⟩ := b n; exact ⟨e,ih h,v⟩⟩

theorem derive_down {F : Set Bits} (i) : derive F (i+1) ⊆ derive F i := fun _ h => h.1

theorem rank_mono {t : Tree Bool} {m n} (h : RankLE t m) (le : m ≤ n) : RankLE t n := by
  induction le with
  | refl => exact h
  | step _ ih => exact eq_empty_of_subset_empty (ih ▸ derive_down _)

theorem prefix_le {d e : Bits} {m n} (le : m ≤ n) (eq : nodes d n = nodes e n) :
    nodes d m = nodes e m := by
  induction le with
  | refl => exact eq
  | step _ ih => exact ih (List.cons.inj eq).2

theorem prefix_bits {d e : Bits} {m n} (le : m < n) (eq : nodes d n = nodes e n) :
    d m = e m := (List.cons.inj (prefix_le le eq)).1

theorem tail_nodes {d e : Bits} {n m} (eq : nodes e (n+m) = nodes d (n+m)) :
    nodes (shift e n) m = nodes (shift d n) m := by
  have h := prefix_le (Nat.le_add_right n m) eq
  rw [nodes_add,nodes_add,h] at eq
  exact List.append_cancel_right eq

theorem tail_ne {d e : Bits} {n} (eq : nodes e n = nodes d n) (ne : e ≠ d) :
    shift e n ≠ shift d n := by
  intro h
  apply ne
  funext i
  by_cases lt : i < n
  · exact prefix_bits lt eq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  exact congrFun h j

theorem derive_cone {t : Tree Bool} {d : Bits} (n i : ℕ) (h : d ∈ derive (B₀ t) i) :
    shift d n ∈ derive (B₀ (cone t (nodes d n))) i := by
  induction i generalizing d with
  | zero =>
    intro j
    change t (nodes (shift d n) j ++ nodes d n) = false
    rw [← nodes_add]
    exact h _
  | succ i ih =>
    refine ⟨ih h.1,fun j => ?_⟩
    obtain ⟨e,g,b,ne⟩ := h.2 (n+j)
    have a := prefix_le (Nat.le_add_right n j) b
    exact ⟨_,by rw [← a];exact ih g,tail_nodes b,tail_ne a ne⟩

theorem thin_of_rank {t : Tree Bool} {n} (h : RankLE t n) : Thin t := by
  classical
  let D := derive (B₀ t)
  have back (i) (c : (D (i+1)).Countable) : (D i).Countable := by
    let U := D i \ D (i+1)
    have isol (d : ↥U) : ∃ m, ∀ e ∈ D i, nodes e m = nodes d.val m → e = d.val := by
      by_contra no
      push Not at no
      exact d.property.2 ⟨d.property.1,no⟩
    choose m hm using isol
    have inj : Injective (fun d : ↥U => nodes d.val (m d)) := by
      intro d e he
      have len := congrArg List.length he
      simp only [branch_length (nodes_branch _)] at len
      dsimp only at he
      rw [len] at he
      exact Subtype.ext (hm e _ d.property.1 he)
    have uc : U.Countable := inj.countable
    exact (uc.union c).mono fun d g => by
      by_cases e : d ∈ D (i+1)
      · exact Or.inr e
      exact Or.inl ⟨g,e⟩
  have aux (i) (a : (D i).Countable) : (D 0).Countable := by
    induction i with
    | zero => exact a
    | succ j ih => exact ih (back j a)
  exact aux n (by rw [show D n = ∅ from h];exact countable_empty)

def Pruned (T : Set Addr) :=
  T.Nonempty ∧ (∀ v d, d::v ∈ T → v ∈ T) ∧ ∀ v ∈ T, ∃ d, d::v ∈ T

def SolePath (T : Set Addr) :=
  ∃ u : ℕ → Addr, Chain u ∧ ∀ i, u i ∈ T ∧ ∀ d, d::u i ∈ T → u (i+1) = d::u i

theorem root_member {T : Set Addr} (h : Pruned T) : [] ∈ T := by
  obtain ⟨v,hv⟩ := h.1
  induction v with
  | nil => exact hv
  | cons d v ih => exact ih (h.2.1 _ _ hv)

-- Choose against the j-th listed branch at the j-th split.
theorem avoid_list {T : Set Addr} (h : Pruned T) (no : ¬SolePath T) (a : ℕ → Bits) :
    ∃ d ∈ branches T, d ∉ range a := by
  classical
  let split := fun v => ∀ b : Bool, b::v ∈ T
  let increment := fun (v : Addr) (n : ℕ) => if split v then n+1 else n
  let chooseDir (i : ℕ) (x : ↥T × ℕ) :=
    if split x.1.val then !(a x.2 i) else (h.2.2 _ x.1.property).choose
  have chosen (i x) : chooseDir i x :: x.1.val ∈ T := by
    unfold chooseDir; split
    · exact ‹split _› _
    exact (h.2.2 _ x.1.property).choose_spec
  let L : ℕ → ↥T × ℕ := Nat.rec (⟨[],root_member h⟩,0)
    (fun i x => (⟨_,chosen i x⟩,increment x.1.val x.2))
  let d := fun i => chooseDir i (L i)
  have eq (i) : nodes d i = (L i).1.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [nodes,ih]
  have mem (i) : nodes d i ∈ T := eq i ▸ (L i).1.property
  have later (n : ℕ) : ∃ i ≥ n, split (nodes d i) := by
    by_contra none
    apply no
    refine ⟨fun i => nodes d (n+i),fun i => ⟨d (n+i),rfl⟩,fun i => ⟨mem _,fun b hb => ?_⟩⟩
    by_cases e : d (n+i) = b
    · exact congrArg (fun x => x :: nodes d (n+i)) e
    apply False.elim
    apply none
    refine ⟨n+i,by omega,fun c => ?_⟩
    have : c = d (n+i) ∨ c = b := by cases c <;> cases b <;> cases j : d (n+i) <;> simp_all
    rcases this with rfl|rfl
    · exact mem (n+i+1)
    exact hb
  let j := fun i => (L i).2
  have next (i) : j (i+1) = if split (nodes d i) then j i+1 else j i := by rw [eq]
  have use (k) : ∃ i, j i = k ∧ split (nodes d i) := by
    have aux (n) : ∃ i, j i = j n ∧ split (nodes d i) := by
      let i := Nat.find (later n)
      obtain ⟨le,sp⟩ := Nat.find_spec (later n)
      refine ⟨i,?_,sp⟩
      have equal (m) (a : n ≤ m) (b : m ≤ i) : j m = j n := by
        induction m,a using Nat.le_induction with
        | base => rfl
        | succ m a ih =>
          rw [next,ite_eq_right (fun f => Nat.find_min (later n) b ⟨a,f⟩),ih (by omega)]
      exact equal _ le le_rfl
    induction k with
    | zero => exact aux 0
    | succ k ih =>
      obtain ⟨i,e,sp⟩ := ih
      obtain ⟨m,em,b⟩ := aux (i+1)
      exact ⟨m,by rw [em,next,ite_eq_left sp,e],b⟩
  refine ⟨d,mem,?_⟩
  rintro ⟨k,e⟩
  obtain ⟨i,ji,sp⟩ := use k
  rw [eq] at sp
  have opp : d i = !(a k i) := by
    change chooseDir i (L i) = _
    unfold chooseDir
    rw [ite_eq_left sp,show (L i).2 = k from ji]
  rw [← e] at opp
  simp at opp

theorem splits {T : Set Addr} (h : Pruned T) (no : ¬SolePath T) :
    ¬(branches T).Countable := by
  intro c
  obtain ⟨d,hd,_⟩ := avoid_list h no (fun _ _ => false)
  obtain ⟨a,e⟩ := c.exists_eq_range ⟨d,hd⟩
  obtain ⟨v,g,b⟩ := avoid_list h no a
  exact b (e ▸ g)

end UPTA

