module
public import UPTA.Rectangles

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


abbrev Labelling (Q : Type) := Tree (Label Q)

def readWord (t : Tree S) (r : Labelling Q) (d : Bits) : ℕ → Bar S Q :=
  fun i => (r (nodes d i),t (nodes d i),d i,r (side d i))

def Locally (A : Aut S Q) (t : Tree S) (r : Labelling Q) :=
  ∀ v, Legal (chosen A) (r v) (t v) (children r v)

def Consistent (A : Aut S Q) (t : Tree S) (r : Labelling Q) :=
  Locally A t r ∧ ∀ d, Suffix A (readWord t r d)

def Truth (A : Aut S Q) (t : Tree S) (r : Labelling Q) :=
  ∀ v, prof A (cone t v) ∈ accepts (r v)

theorem direction_at (v : Addr) (d : Bits) :
    ∃ w : Bits, nodes w v.length = v ∧ shift w v.length = d := by
  induction v generalizing d with
  | nil => exact ⟨d,rfl,shift_zero _⟩
  | cons c v ih =>
    let u := fun n => match n with | 0 => c | i+1 => d i
    obtain ⟨w,e,s⟩ := ih u
    have b : w v.length = c := congrFun s 0
    refine ⟨w,by rw [List.length_cons,nodes,b,e],?_⟩
    rw [List.length_cons,← shifted_twice,s]
    funext i
    simp only [shift,Nat.add_comm 1 i];rfl

theorem shift_read (t : Tree S) (r : Labelling Q) (d : Bits) (n) :
    shift (readWord t r d) n =
      readWord (cone t (nodes d n)) (cone r (nodes d n)) (shift d n) := by
  funext i
  change readWord t r d (n+i) = _
  simp only [readWord,nodes_add,side_add,cone]
  rfl

variable {A : Aut S Q} {t : Tree S} {r : Labelling Q}

theorem Locally.below (h : Locally A t r) (v) : Locally A (cone t v) (cone r v) :=
  fun w => h (w ++ v)

theorem Truth.below (h : Truth A t r) (v) : Truth A (cone t v) (cone r v) := by
  intro w;rw [subcone];exact h _

theorem Consistent.below (h : Consistent A t r) (v) : Consistent A (cone t v) (cone r v) := by
  refine ⟨h.1.below v,fun d i => ?_⟩
  obtain ⟨w,e,b⟩ := direction_at v d
  have g := h.2 w (v.length+i)
  rw [← shifted_twice,shift_read,e,b] at g
  exact g

theorem Consistent.safe (h : Consistent A t r) (d : Bits) : Safe A (readWord t r d) := by
  simpa only [shift_zero] using h.2 d 0

theorem side_word (A : Aut S Q) (t : Tree S) (r : Labelling Q) (d : Bits) (b : ℕ → Tree S) :
    prof A ((sides d).fill t b) = along A (readWord t r d) (prof A ∘ b) := by
  let u := (sides d).fill t b
  have spineNode (i) : u (nodes d i) = t (nodes d i) := by
    apply Cut.outside
    rintro ⟨j,v,h⟩
    have e : v ++ side d j = nodes d i := h
    have k := congrArg (whereAt d) e
    simp at k
  have off (i) : cone u (side d i) = b i := (sides d).filled _ _ _
  ext q
  change q ∈ prof A u ↔ _
  rw [track_iff A _ d]
  simp only [comp_def,spineNode,off,along,mem_ofPred_eq,readWord]

theorem restore (H : Cut I) (t : Tree S) :
    H.fill t (fun i => cone t (H.atNode i)) = t := by
  apply H.ext
  · exact fun _ e => H.outside _ _ e
  exact fun _ => H.filled _ _ _

theorem row_above [Finite Q] (h : Locally A t r) {u : Tree S} {v : Addr} (a : u v = t v)
    (b : ∀ d, prof A (cone u (d::v)) ∈ accepts (r (d::v))) :
    prof A (cone u v) ∈ accepts (r v) := by
  rw [← parent_eq,cone_nil,a,subcone,subcone]
  exact rectangle (h v) (x := fun d => prof A (cone u (d::v))) b

variable [Finite Q]

theorem side_section (h : Locally A t r) (a : Truth A t r) (d : Bits) (i : ℕ) :
    accepts (r (side d i)) ⊆ SectionAt (Surface A (sides d) t (accepts (r [])))
      (fun j => prof A (cone t (side d j))) i := by
  classical
  intro x g
  obtain ⟨w,rfl⟩ := (factors (h (nodes d i)) (!d i)).2.1.1 g
  let H := sides d
  let b := fun j => cone t (side d j)
  let u := H.fill t (update b i w)
  have out (n) : u (nodes d n) = t (nodes d n) := by
    apply H.outside
    rintro ⟨j,z,hj⟩
    have k := congrArg (whereAt d) (show z ++ side d j = nodes d n from hj)
    simp at k
  have other (j) : prof A (cone u (side d j)) ∈ accepts (r (side d j)) := by
    change prof A (cone _ (H.atNode j)) ∈ _
    rw [H.filled]
    by_cases e : j = i
    · subst j;rw [update_self];exact g
    rw [update_of_ne e]; exact a _
  have after : cone u (nodes d (i+1)) = cone t (nodes d (i+1)) := by
    apply (sides (shift d (i+1))).ext
    · intro v o
      obtain ⟨j,rfl⟩ := sides_out o
      rw [cone,cone,← nodes_add];exact out _
    intro j
    change cone _ (side _ _) = cone _ (side _ _)
    rw [subcone,subcone,← side_add]
    exact (H.filled _ _ (i+1+j)).trans (update_of_ne (by omega : i+1+j ≠ i) _ _)
  have all (n) (le : n ≤ i+1) : prof A (cone u (nodes d n)) ∈ accepts (r (nodes d n)) := by
    induction le using Nat.decreasingInduction with
    | self => rw [after];exact a _
    | of_succ j _ ih =>
      apply row_above h (out _)
      intro c
      by_cases e : c = d j
      · subst c;exact ih
      have f : c = !d j := by cases c <;> cases k : d j <;> simp_all
      rw [f]; exact other _
  refine ⟨update b i w,fun j => ?_,?_⟩
  · by_cases e : j = i
    · subst j;rw [update_self,update_self]
    rw [update_of_ne e,update_of_ne e]
  have z := all 0 (Nat.zero_le _)
  rw [nodes,cone_root] at z
  exact z

theorem true_safe (h : Locally A t r) (a : Truth A t r) (d : Bits) :
    Safe A (readWord t r d) := by
  let H := sides d
  let D := accepts (r [])
  let x := fun j => prof A (cone t (side d j))
  let F := Surface A H t D
  have ad := (chosen_iff.mp (h [])).1
  have mem : x ∈ F := by
    refine ⟨fun j => cone t (H.atNode j),fun _ => rfl,?_⟩
    rw [restore]
    simpa only [cone_root] using! a []
  intro y g
  have box : InBox A F x y := by
    intro i
    have atom := factors (h (nodes d i)) (!d i)
    exact atom_inside (side_section h a d i) (onehole ad mem i).1 atom (a _) (g i)
  obtain ⟨b,e,good⟩ := (substitute ad mem box).1
  have eq : prof A ∘ b = y := funext e
  rw [← eq,← side_word]
  exact good

theorem true_consistent (h : Locally A t r) (a : Truth A t r) : Consistent A t r := by
  refine ⟨h,fun d i => ?_⟩
  rw [shift_read]
  exact true_safe (h.below _) (a.below _) _

theorem truelabel (ad : Unamb (Lang A)) (g : Lang A t) :
    ∃ r, (candidate (rootLabel A) (chosen A)).Valid (Suffix A) t r ∧ Truth A t r := by
  classical
  let ok := fun v D => Admissible A (accepts D) ∧ prof A (cone t v) ∈ accepts D
  have next (v D) : ∃ l, ok v D → Legal (chosen A) D (t v) l ∧ ∀ d, ok (d::v) (l d) := by
    by_cases e : ok v D
    · have m := e.2
      rw [← parent_eq,cone_nil,subcone,subcone] at m
      obtain ⟨l,le,h⟩ := rectangle_exists e.1
        (x := fun d => prof A (cone t (d::v))) (fun d => ⟨_,rfl⟩) m
      exact ⟨l,fun _ => ⟨le,fun d => ⟨(factors le d).2.1,h d⟩⟩⟩
    exact ⟨fun _ => D,fun a => (e a).elim⟩
  choose f hf using next
  let r := descend (rootLabel A) f
  have all (v) : ok v (r v) := by
    induction v with
    | nil => exact ⟨root_good ad,by rw [cone_root]; exact (root_mem A t).mpr g⟩
    | cons d v ih => exact (hf _ _ ih).2 d
  have localRows : Locally A t r := fun v => (hf _ _ (all v)).1
  have truth : Truth A t r := fun v => (all v).2
  exact ⟨r,⟨rfl,localRows,(true_consistent localRows truth).2⟩,truth⟩

end UPTA

