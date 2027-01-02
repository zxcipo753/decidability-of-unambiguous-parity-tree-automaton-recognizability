module
public import Mathlib.Data.Finset.Max
public import UPTA.Rays

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def Link (A : Aut S Q) (a : S) (d : Bool) (s : Set Q) (q k : Q) :=
  ∃ l : Bool → Q, A.edge q a l ∧ l d = k ∧ l (!d) ∈ s

def Track (A : Aut S Q) (d : Bits) (a : ℕ → S) (x : ℕ → Set Q) (q : Q) :=
  ∃ u : ℕ → Q, u 0 = q ∧ (∀ i, Link A (a i) (d i) (x i) (u i) (u (i+1))) ∧ Wins (A.color ∘ u)

theorem track_iff (A : Aut S Q) (t : Tree S) (d : Bits) (q : Q) :
    q ∈ prof A t ↔ Track A d (t ∘ nodes d) (fun i => prof A (cone t (side d i))) q := by
  constructor
  · rintro ⟨r,e,g⟩
    exact ⟨r ∘ nodes d,e,fun i => ⟨_,g.1 _,rfl,g.mem _⟩,g.2 _ (nodes_branch _)⟩
  rintro ⟨u,rfl,h,w⟩
  choose l row go b start ok using h
  let r := ray d u b
  refine ⟨r,ray_node _ _ _ 0,assemble (d := d) ?_ ?_ ?_⟩
  · intro i
    have eq : (fun c => r (c :: nodes d i)) = l i := by
      funext c
      by_cases e : c = d i
      · subst c
        exact (ray_node d u b (i+1)).trans (go i).symm
      rw [show c = !d i by cases c <;> cases j : d i <;> simp_all]
      exact (congrFun (ray_side d u b i) []).trans (start i)
    rw [eq,show r (nodes d i) = u i from ray_node ..]
    exact row i
  · simpa only [r,ray_node,comp_def] using w
  · intro i
    rw [show cone r (side d i) = b i from ray_side ..]
    exact ok i

theorem ray_track (A : Aut S Q) (d : Bits) (a : ℕ → S) (s : ℕ → Tree S) (q : Q) :
    q ∈ prof A (ray d a s) ↔ Track A d a (prof A ∘ s) q := by
  simpa only [comp_def,ray_node,ray_side] using track_iff A (ray d a s) d q

-- A nonempty block records exactly the priorities before its last boundary.
def Segment (A : Aut S Q) (d : Bits) (a : ℕ → S) (x : ℕ → Set Q) (n : ℕ)
    (q : Q) (k : ℕ) (r : Q) :=
  ∃ u : ℕ → Q, u 0 = q ∧ u n = r ∧
    (∀ i < n, Link A (a i) (d i) (x i) (u i) (u (i+1))) ∧
    (∀ i < n, A.color (u i) ≤ k) ∧ ∃ i < n, A.color (u i) = k

def InfiniteWalk (R : Q → ℕ → Q → Prop) (q : Q) :=
  ∃ (u : ℕ → Q) (c : ℕ → ℕ), u 0 = q ∧ (∀ i, R (u i) (c i) (u (i+1))) ∧ Wins c

def EvenLoop (R : Q → ℕ → Q → Prop) (q : Q) :=
  ∃ (u : ℕ → Q) (c : ℕ → ℕ) (i j : ℕ), u 0 = q ∧ i < j ∧ u i = u j ∧
    (∀ m < j, R (u m) (c m) (u (m+1))) ∧ ∃ k, k % 2 = 0 ∧
    (∀ m, i ≤ m → m < j → c m ≤ k) ∧ ∃ m, i ≤ m ∧ m < j ∧ c m = k

theorem repeated [Finite Q] (u : ℕ → Q) {P : ℕ → Prop} (h : Often P) (n : ℕ) :
    ∃ i j, n ≤ i ∧ i < j ∧ u i = u j ∧ P i ∧ P j := by
  choose v hv using h
  let L : ℕ → ℕ := Nat.rec (v n) (fun _ p => v (p+1))
  have inc : StrictMono L := strictMono_nat_of_lt_succ fun i => (hv (L i + 1)).1
  have lb (i) : n ≤ L i := (hv n).1.trans (inc.monotone (Nat.zero_le i))
  have sat (i) : P (L i) := by cases i with
    | zero => exact (hv n).2
    | succ i => exact (hv _).2
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (u ∘ L)
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨_,_,lb _,inc a,eq,sat _,sat _⟩
  exact ⟨_,_,lb _,inc a,eq.symm,sat _,sat _⟩

theorem loop_iff [Finite Q] (R : Q → ℕ → Q → Prop) (q : Q) :
    InfiniteWalk R q ↔ EvenLoop R q := by
  constructor
  · rintro ⟨u,c,start,path,k,even,⟨n,hi⟩,often⟩
    obtain ⟨i,j,l,t,e,b,_⟩ := repeated u often n
    change c i = k at b
    exact ⟨u,c,i,j,start,t,e,fun m _ => path m,k,even,
      fun m r _ => hi _ (l.trans r),i,le_rfl,t,b⟩
  rintro ⟨u,c,i,j,start,t,e,path,k,even,le,hit⟩
  refine ⟨u ∘ cursor i j,c ∘ cursor i j,start,fun n => ?_,k,even,
    cursor_peak t c _ le hit⟩
  have z := path _ (cursor_bounds t n).1
  simp only [comp_apply,cursor]
  split
  · rename_i eq; rw [eq,← e] at z; exact z
  exact z

theorem blocks_win {c z : ℕ → ℕ} {n : ℕ} (pos : 0 < n)
    (bound : ∀ j, ∀ i < n, c (n*j+i) ≤ z j) (hit : ∀ j, ∃ i < n, c (n*j+i) = z j) :
    Wins c ↔ Wins z := by
  have lo (j : ℕ) : j ≤ n*j := Nat.le_mul_of_pos_left _ pos
  have tail (a j : ℕ) (hj : n*a ≤ j) : a ≤ j / n := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]; exact hj
  have rep (j : ℕ) : n*(j/n)+j%n = j := Nat.div_add_mod _ _
  constructor
  · rintro ⟨k,even,⟨a,ha⟩,often⟩
    have high (j) (hj : a ≤ j) : z j ≤ k := by
      obtain ⟨i,_,e⟩ := hit j
      rw [← e]; exact ha _ (by have := lo j; omega)
    refine ⟨k,even,⟨a,high⟩,fun j => ?_⟩
    obtain ⟨m,hm,em⟩ := often (n * max j a)
    have h := tail _ _ hm
    have b := bound (m/n) (m%n) (Nat.mod_lt _ pos)
    rw [rep] at b
    exact ⟨_,(le_max_left j a).trans h,le_antisymm (high _ ((le_max_right j a).trans h)) (em ▸ b)⟩
  rintro ⟨k,even,⟨a,ha⟩,often⟩
  refine ⟨k,even,⟨n*a,fun j hj => ?_⟩,fun j => ?_⟩
  · have b := bound (j/n) (j%n) (Nat.mod_lt _ pos)
    rw [rep] at b
    exact b.trans (ha _ (tail _ _ hj))
  obtain ⟨m,hm,em⟩ := often j
  obtain ⟨i,_,e⟩ := hit m
  exact ⟨_,by have := lo m; show j ≤ n*m+i; omega,e.trans em⟩

theorem maximum_block (c : ℕ → ℕ) (n : ℕ) (pos : 0 < n) :
    ∃ k, (∀ i < n, c i ≤ k) ∧ ∃ i < n, c i = k := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (Finset.range n) c
    ⟨0,Finset.mem_range.mpr pos⟩
  exact ⟨_,fun j hj => h j (Finset.mem_range.mpr hj),i,Finset.mem_range.mp hi,rfl⟩

theorem period [Finite Q] (A : Aut S Q) (d : Bits) (a : ℕ → S) (s : ℕ → Tree S)
    (n : ℕ) (pos : 0 < n) (per : ∀ i, d (i+n) = d i ∧ a (i+n) = a i ∧
      prof A (s (i+n)) = prof A (s i)) (q : Q) :
    q ∈ prof A (ray d a s) ↔ EvenLoop (Segment A d a (prof A ∘ s) n) q := by
  rw [ray_track,← loop_iff]
  have eq (j i) : d (n*j+i) = d i ∧ a (n*j+i) = a i ∧ prof A (s (n*j+i)) = prof A (s i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,Nat.add_right_comm]
      exact ⟨(per _).1.trans ih.1,(per _).2.1.trans ih.2.1,(per _).2.2.trans ih.2.2⟩
  constructor
  · rintro ⟨u,e,t,w⟩
    choose z b m using fun j => maximum_block (fun i => A.color (u (n*j+i))) n pos
    refine ⟨fun j => u (n*j),z,by simpa using e,fun j => ?_,(blocks_win pos b m).mp w⟩
    refine ⟨fun i => u (n*j+i),rfl,by simp only [Nat.mul_succ],?_,b j,m j⟩
    intro i _
    simpa only [comp_apply,(eq j i).1,(eq j i).2.1,(eq j i).2.2,Nat.add_assoc] using t (n*j+i)
  rintro ⟨v,c,ini,path,win⟩
  choose u first last step b m using path
  let p := fun k => u (k/n) (k%n)
  have atBlock (j i) (hi : i < n) : p (n*j+i) = u j i := by
    unfold p
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have endpoint (j i) (hi : i ≤ n) : p (n*j+i) = u j i := by
    rcases hi.eq_or_lt with e|lt
    · subst i; rw [← Nat.mul_succ,last,← Nat.add_zero (n*(j+1)),atBlock _ _ pos,first]
    exact atBlock _ _ lt
  refine ⟨p,by simpa [first,ini] using atBlock 0 0 pos,?_,(blocks_win (c := A.color ∘ p) pos ?_ ?_).mpr win⟩
  · intro k
    obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < n ∧ n*j+i = k := ⟨k/n,k%n,Nat.mod_lt _ pos,Nat.div_add_mod _ _⟩
    rw [atBlock j i hi,Nat.add_assoc,endpoint j (i+1) hi,comp_apply,(eq j i).1,(eq j i).2.1,(eq j i).2.2]
    exact step _ _ hi
  · intro j i hi; rw [comp_apply,atBlock j i hi]; exact b _ _ hi
  · intro j; obtain ⟨i,hi,e⟩ := m j
    exact ⟨i,hi,by rw [comp_apply,atBlock j i hi,e]⟩

end UPTA

