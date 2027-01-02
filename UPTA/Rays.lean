module
public import UPTA.Grafting
public import UPTA.Spine

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


abbrev Bits := ℕ → Bool
def side (d : Bits) (i : ℕ) : Addr := (!d i) :: nodes d i

def whereAt (d : Bits) : Addr → ℕ ⊕ (ℕ × Addr)
  | [] => .inl 0
  | b::v => match whereAt d v with
    | .inl i => if b = d i then .inl (i+1) else .inr (i,[])
    | .inr (i,w) => .inr (i,b::w)

@[simp] theorem atNodes (d : Bits) (i) : whereAt d (nodes d i) = .inl i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [nodes,whereAt,ih]

@[simp] theorem atSide (d : Bits) (i) (u : Addr) :
    whereAt d (u ++ side d i) = .inr (i,u) := by
  induction u with
  | nil => simp [side,whereAt]
  | cons b u ih => simp [whereAt,ih]

theorem locate (d : Bits) (v : Addr) :
    (∃ i, v = nodes d i) ∨ ∃ i u, v = u ++ side d i := by
  induction v with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b v ih =>
    rcases ih with ⟨i,rfl⟩|⟨i,u,rfl⟩
    · by_cases e : b = d i
      · exact Or.inl ⟨i+1,by rw [e];rfl⟩
      exact Or.inr ⟨i,[],by simp [side,show b = !d i by cases b <;> cases h : d i <;> simp_all]⟩
    exact Or.inr ⟨i,b::u,rfl⟩

def sides (d : Bits) : Cut ℕ where
  atNode := side d
  disjoint := by
    intro i j v w h
    have := congrArg (whereAt d) h
    simpa using (show i = j by simp at this; exact this.1)

theorem sides_out {d : Bits} {v : Addr} (h : ¬ (sides d).Inside v) :
    ∃ i, v = nodes d i := (locate d v).resolve_right (fun ⟨_,_,e⟩ => h ⟨_,_,e.symm⟩)

def ray (d : Bits) (a : ℕ → S) (s : ℕ → Tree S) (v : Addr) :=
  match whereAt d v with
  | .inl i => a i
  | .inr (i,w) => s i w

@[simp] theorem ray_node (d : Bits) (a : ℕ → S) (s : ℕ → Tree S) (i) :
    ray d a s (nodes d i) = a i := by simp [ray]
@[simp] theorem ray_side (d : Bits) (a : ℕ → S) (s : ℕ → Tree S) (i) :
    cone (ray d a s) (side d i) = s i := by funext u; simp [cone,ray]

theorem nodes_add (d : Bits) (i j : ℕ) :
    nodes d (i+j) = nodes (shift d i) j ++ nodes d i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,nodes,ih,nodes,List.cons_append]; rfl

theorem side_add (d : Bits) (i j : ℕ) :
    side d (i+j) = side (shift d i) j ++ nodes d i := by
  rw [side,nodes_add]; rfl

theorem ray_cone (d : Bits) (a : ℕ → S) (s : ℕ → Tree S) (n) :
    cone (ray d a s) (nodes d n) = ray (shift d n) (shift a n) (shift s n) := by
  apply (sides (shift d n)).ext
  · intro v h
    obtain ⟨i,rfl⟩ := sides_out h
    rw [cone,← nodes_add,ray_node,ray_node];rfl
  intro i
  change cone _ (side _ _) = cone _ (side _ _)
  rw [subcone,← side_add,ray_side,ray_side];rfl

theorem branch_dirs {u : ℕ → Addr} (b : Branch u) : ∃ d : Bits, u = nodes d := by
  choose d e using b.2
  refine ⟨d,funext fun n => ?_⟩
  induction n with
  | zero => exact b.1
  | succ i ih => rw [e,ih,nodes]

theorem split_branch (d : Bits) {u : ℕ → Addr} (b : Branch u) :
    u = nodes d ∨ ∃ n, u (n+1) = side d n := by
  by_cases e : ∃ n, u (n+1) = side d n
  · exact Or.inr e
  left
  funext i
  induction i with
  | zero => exact b.1
  | succ i ih =>
    obtain ⟨c,h⟩ := b.2 i
    rw [ih] at h
    by_cases k : c = d i
    · rw [h,k,nodes]
    exact (e ⟨i,by rw [h,side,show c = !d i by cases c <;> cases j : d i <;> simp_all]⟩).elim

theorem win_from {u : ℕ → Addr} (b : Branch u) (n : ℕ) {c : Tree ℕ}
    (win : AllWin (cone c (u n))) : Wins (fun i => c (u i)) := by
  obtain ⟨w,hw,e⟩ := tail_chain b.2 n
  apply (wins_tail (q := fun i => cone c (u n) (w i)) n ?_).mpr (win w hw)
  intro i hi
  have eq := e (i-n)
  rw [Nat.add_sub_of_le hi] at eq
  exact congrArg c eq

theorem assemble {A : Aut S Q} {t : Tree S} {r : Tree Q} {d : Bits}
    (rows : ∀ i, A.edge (r (nodes d i)) (t (nodes d i)) (fun c => r (c :: nodes d i)))
    (win : Wins (fun i => A.color (r (nodes d i))))
    (good : ∀ i, Success A (cone t (side d i)) (cone r (side d i))) : Success A t r := by
  constructor
  · intro v
    rcases locate d v with ⟨i,rfl⟩|⟨i,u,rfl⟩
    · exact rows _
    exact (good i).1 u
  intro u br
  rcases split_branch d br with rfl|⟨i,e⟩
  · exact win
  apply win_from (c := A.color ∘ r) br (i+1)
  rw [e]
  exact (good i).2

def pair (x y : Q) (d : Bool) := if d then y else x

def parent (A : Aut S Q) (a : S) (x y : Set Q) : Set Q :=
  {q | ∃ l : Bool → Q, A.edge q a l ∧ ∀ d, l d ∈ pair x y d}

def fork (a : S) (x : Bool → Tree S) (v : Addr) :=
  match v.reverse with
  | [] => a
  | d::u => x d u.reverse

@[simp] theorem fork_root (a : S) (x : Bool → Tree S) : fork a x [] = a := rfl
@[simp] theorem fork_cone (a : S) (x : Bool → Tree S) (d : Bool) :
    cone (fork a x) [d] = x d := by funext u; simp [cone,fork]

theorem fork_eta (t : Tree S) : fork (t []) (fun d => cone t [d]) = t := by
  funext v
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton u d _ => exact congrFun (fork_cone _ _ d) u

theorem fork_run {A : Aut S Q} {t : Tree S} {q : Q} {b : Bool → Tree Q}
    (edge : A.edge q (t []) (fun d => b d []))
    (good : ∀ d, Success A (cone t [d]) (b d)) : Success A t (fork q b) := by
  constructor
  · intro v
    induction v using List.reverseRecOn with
    | nil =>
      have e : (fun d => fork q b [d]) = (fun d => b d []) :=
        funext fun d => congrFun (fork_cone q b d) []
      rw [e]
      exact edge
    | append_singleton u d _ =>
      simpa only [← fork_cone q b d,cone,List.cons_append] using (good d).1 u
  intro u br
  apply win_from (c := A.color ∘ fork q b) br 1
  obtain ⟨d,eq⟩ := br.2 0
  rw [eq,br.1]
  change AllWin (A.color ∘ cone (fork q b) [d])
  rw [fork_cone]
  exact (good d).2

theorem extend_row {A : Aut S Q} {t : Tree S} {q : Q} {l : Bool → Q}
    (e : A.edge q (t []) l) (ok : ∀ d, l d ∈ prof A (cone t [d])) :
    ∃ r, r [] = q ∧ Success A t r ∧ ∀ d, r [d] = l d := by
  choose b h g using ok
  exact ⟨fork q b,rfl,fork_run (by simpa only [h] using e) g,fun d =>
    (congrFun (fork_cone q b d) []).trans (h d)⟩

theorem parent_eq (A : Aut S Q) (t : Tree S) :
    parent A (t []) (prof A (cone t [false])) (prof A (cone t [true])) = prof A t := by
  ext q
  constructor
  · rintro ⟨l,e,h⟩
    obtain ⟨r,i,g,_⟩ := extend_row (t := t) e (fun d => by cases d; exact h false; exact h true)
    exact ⟨r,i,g⟩
  rintro ⟨r,rfl,s⟩
  exact ⟨_,s.1 [],fun d => by cases d <;> exact s.mem _⟩

theorem unique_row {A : Aut S Q} (un : Statewise A) {t : Tree S} {r : Tree Q}
    (s : Success A t r) {l : Bool → Q} (e : A.edge (r []) (t []) l)
    (ok : ∀ d, l d ∈ prof A (cone t [d])) : ∀ d, r [d] = l d := by
  obtain ⟨u,i,g,h⟩ := extend_row e ok
  rw [un _ rfl i s g]
  exact h

end UPTA

