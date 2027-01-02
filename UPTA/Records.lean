module
public import UPTA.MSO
public import UPTA.Erasure

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace MSO
abbrev Record (Q : Type) := Set Q × Set Q

def record (A : Aut Flagged Q) (t : Ranked) : Record Q :=
  (prof A (blank t),{q | ∃ v, Leaf t v ∧ q ∈ prof A (pointed t v)})

def joinRecord (A : Aut Flagged Q) (x y : Record Q) : Record Q :=
  (parent A (false,false) x.1 y.1, {q | ∃ d : Bool, ∃ l : Bool → Q,
    A.edge q (false,false) l ∧ l d ∈ (pair x y d).2 ∧ l (!d) ∈ (pair x y (!d)).1})

variable {A : Aut Flagged Q} {t : Ranked}

theorem leaf_down (z : t [] = false) (d : Bool) (v : Addr) :
    Leaf t (v ++ [d]) ↔ Leaf (cone t [d]) v := by
  rw [Leaf,live_append]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨⟨trivial,z⟩,h.1⟩,h.2⟩⟩

theorem flag_down (t : Ranked) (d : Bool) (v : Addr) :
    cone (pointed t (v ++ [d])) [d] = pointed (cone t [d]) v := by
  funext u
  exact Prod.ext rfl (Bool.eq_iff_iff.mpr (by simp [pointed,withFlag,cone,flag]))

theorem blank_opposite (t : Ranked) (d : Bool) (v : Addr) :
    cone (pointed t (v ++ [d])) [!d] = blank (cone t [!d]) := by
  funext u
  have ne : u ++ [!d] ≠ v ++ [d] := by
    intro a
    have e := congrArg List.reverse a
    simp at e
  exact Prod.ext rfl (Bool.eq_false_iff.mpr (fun a => ne ((flag_iff ..).mp a)))

theorem flag_root (t : Ranked) (d : Bool) (v : Addr) :
    pointed t (v ++ [d]) [] = (t [],false) := by simp [pointed,withFlag,flag]

theorem pair_children {X : Type} (s : Bool → X) (d) : pair (s false) (s true) d = s d :=
  by cases d <;> rfl

theorem flag_row {q : Q} {l : Bool → Q} {d} {v}
    (z : t [] = false) (row : A.edge q (false,false) l)
    (inFlag : l d ∈ prof A (pointed (cone t [d]) v))
    (off : l (!d) ∈ prof A (blank (cone t [!d]))) :
    q ∈ prof A (pointed t (v ++ [d])) := by
  have edge : A.edge q (pointed t (v ++ [d]) []) l := by rw [flag_root,z];exact row
  have children (i) : l i ∈ prof A (cone (pointed t (v ++ [d])) [i]) := by
    by_cases e : i = d
    · subst i;rw [flag_down];exact inFlag
    have n : i = !d := by cases i <;> cases d <;> simp_all
    rw [n,blank_opposite];exact off
  obtain ⟨r,i,g,_⟩ := extend_row edge children
  exact ⟨_,i,g⟩

theorem record_eq (A : Aut Flagged Q) (z : t [] = false) :
    record A t = joinRecord A (record A (cone t [false])) (record A (cone t [true])) := by
  let s := fun d => record A (cone t [d])
  apply Prod.ext
  · have e := parent_eq A (blank t)
    rw [show blank t [] = (false,false) from Prod.ext z rfl] at e
    exact e.symm
  ext q
  constructor
  · rintro ⟨v,h,r,i,g⟩
    induction v using List.reverseRecOn generalizing r with
    | nil => exact (Bool.false_ne_true (z.symm.trans h.2)).elim
    | append_singleton u d _ =>
      refine ⟨d,children r [],?_,?_,?_⟩
      · have e := g.1 []
        rw [flag_root,z,i] at e;exact e
      · have a := g.mem [d]
        rw [flag_down] at a
        rw [pair_children s]
        exact ⟨_,(leaf_down z d u).mp h,a⟩
      have a := g.mem [!d]
      rw [blank_opposite] at a
      rw [pair_children s];exact a
  rintro ⟨d,l,row,a,b⟩
  rw [pair_children s] at a b
  obtain ⟨v,h,e⟩ := a
  exact ⟨_,(leaf_down z d v).mpr h,flag_row z row e b⟩

def Small (t : Ranked) := ∃ n, RankLE t n

theorem small_binary {x y : Ranked} (p : Small x) (q : Small y) :
    Small (fork false (pair x y)) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  refine ⟨max i j,rank_fork _ ?_⟩
  rintro (_|_)
  · exact rank_mono a (le_max_left ..)
  exact rank_mono b (le_max_right ..)

def Available (A : Aut Flagged Q) : Set (Record Q) :=
  {p | ∃ t, Small t ∧ record A t = p}

open Classical in
noncomputable def rep (A : Aut Flagged Q) (p : Record Q) :=
  if h : p ∈ Available A then h.choose else marked

theorem rep_ok (A : Aut Flagged Q) (p : Record Q) (h : p ∈ Available A) :
    Small (rep A p) ∧ record A (rep A p) = p := by
  rw [rep,dite_eq_left h];exact h.choose_spec

noncomputable def recordTree (A : Aut Flagged Q) (w : ℕ → Letter (Record Q)) :=
  ray (Prod.fst ∘ w) (fun _ => false) (fun i => rep A (w i).2)
noncomputable def limitRecord (A : Aut Flagged Q) (w : ℕ → Letter (Record Q)) :=
  record A (recordTree A w)

theorem record_small [Finite Q] (A : Aut Flagged Q) (w : ℕ → Letter (Record Q)) :
    Small (recordTree A w) := by
  classical
  have a (p) : Small (rep A p) := by
    by_cases e : p ∈ Available A
    · exact (rep_ok A p e).1
    rw [rep,dite_eq_right e];exact ⟨_,marked_good.2⟩
  choose n h using a
  obtain ⟨m,b⟩ := Effective.finite_ceiling n
  exact ⟨_,rank_ray _ _ (fun _ => rank_mono (h _) (b _))⟩

theorem record_binary (A : Aut Flagged Q) (x y : Ranked) :
    record A (fork false (pair x y)) = joinRecord A (record A x) (record A y) := by
  rw [record_eq A (fork_root ..),fork_cone,fork_cone];rfl

theorem record_closed [Finite Q] (A : Aut Flagged Q) :
    Closed (joinRecord A) (limitRecord A) (Available A) := by
  constructor
  · rintro _ ⟨x,h,rfl⟩ _ ⟨y,g,rfl⟩
    exact ⟨_,small_binary h g,record_binary ..⟩
  exact fun w _ _ => ⟨_,record_small _ w,rfl⟩

theorem record_rotate (A : Aut Flagged Q) (w : ℕ → Letter (Record Q))
    (a : ∀ i, (w i).2 ∈ Available A) :
    limitRecord A w = ctx (joinRecord A) (w 0) (limitRecord A (shift w 1)) := by
  let t := recordTree A w
  let d := Prod.fst ∘ w
  have e := record_eq A (t := t) (ray_node d _ _ 0)
  have c : cone t [d 0] = recordTree A (shift w 1) := ray_cone d _ _ 1
  have b : record A (cone t [!d 0]) = (w 0).2 := by
    rw [show cone t [!d 0] = rep A (w 0).2 from ray_side d _ _ 0]
    exact (rep_ok A _ (a _)).2
  change record A t = ctx _ (d 0,(w 0).2) _
  rw [e,← b]
  change _ = ctx _ _ (record A (recordTree A (shift w 1)))
  rw [← c]
  cases d 0 <;> rfl

end MSO
end UPTA

