module
public import UPTA.Inclusion

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Summary

abbrev Edges (Q : Type) := Q → ℕ → Q → Prop
abbrev Symbol (Q : Type) := Letter (Set Q)

def mul (R U : Edges Q) : Edges Q := fun q k r =>
  ∃ p i j, R q i p ∧ U p j r ∧ max i j = k

theorem associative (R U W : Edges Q) : mul (mul R U) W = mul R (mul U W) := by
  funext q k r
  apply propext
  constructor
  · rintro ⟨p,i,j,⟨s,a,b,e,f,rfl⟩,g,rfl⟩
    exact ⟨_,_,_,e,⟨_,_,_,f,g,rfl⟩,(max_assoc a b j).symm⟩
  rintro ⟨p,i,j,e,⟨s,a,b,f,g,rfl⟩,rfl⟩
  exact ⟨_,_,_,⟨_,_,_,e,f,rfl⟩,g,max_assoc i a b⟩

variable (A : Aut Bool Q)

def letter (c : Symbol Q) : Edges Q :=
  fun q i r => A.color q = i ∧ Link A false c.1 c.2 q r

def composite : List (Symbol Q) → Edges Q
  | [] => fun _ _ _ => False
  | [c] => letter A c
  | c::d::l => mul (letter A c) (composite (d::l))

def traversal (w : ℕ → Symbol Q) (n : ℕ) :=
  Segment A (Prod.fst ∘ w) (fun _ => false) (Prod.snd ∘ w) n

theorem one (w : ℕ → Symbol Q) : traversal A w 1 = letter A (w 0) := by
  funext q k r
  apply propext
  constructor
  · rintro ⟨u,rfl,rfl,g,_,i,lt,h⟩
    have : i = 0 := by omega
    subst i
    exact ⟨h,g 0 (by decide)⟩
  rintro ⟨e,g⟩
  let u : ℕ → Q := fun i => if i = 0 then q else r
  refine ⟨u,rfl,rfl,?_,?_,0,by decide,e⟩
  · intro i h
    have : i = 0 := by omega
    subst i;exact g
  intro i h
  have : i = 0 := by omega
  subst i;exact e.le

theorem more (w : ℕ → Symbol Q) (n : ℕ) (pos : 0 < n) :
    traversal A w (n+1) = mul (letter A (w 0)) (traversal A (shift w 1) n) := by
  funext q k r
  apply propext
  have e (j) : shift w 1 j = w (j+1) := by simp [shift,Nat.add_comm]
  constructor
  · rintro ⟨u,rfl,rfl,path,bd,i,lt,hit⟩
    obtain ⟨m,b,j,lj,em⟩ := maximum_block (fun a => A.color (u (a+1))) n pos
    refine ⟨u 1,_,m,⟨rfl,path 0 (by omega)⟩,
      ⟨fun a => u (a+1),rfl,rfl,?_,b,j,lj,em⟩,?_⟩
    · intro a ha
      simp only [comp_apply,e]
      exact path _ (Nat.succ_lt_succ ha)
    apply le_antisymm (max_le (bd 0 (by omega)) (em ▸ bd _ (Nat.succ_lt_succ lj)))
    rw [← hit]
    cases i with
    | zero => exact le_max_left ..
    | succ i => exact (b i (by omega)).trans (le_max_right ..)
  rintro ⟨p,i,j,⟨rfl,row⟩,⟨v,hv,rfl,g,le,a,lt,hit⟩,rfl⟩
  let u : ℕ → Q := fun m => match m with | 0 => q | r+1 => v r
  refine ⟨u,rfl,rfl,?_,?_,?_⟩
  · rintro (_|i) hi
    · change Link A false (w 0).1 (w 0).2 q (v 0)
      rw [hv];exact row
    have h := g i (Nat.lt_of_succ_lt_succ hi)
    simp only [comp_apply,e] at h
    exact h
  · rintro (_|i) hi
    · exact le_max_left ..
    exact (le i (Nat.lt_of_succ_lt_succ hi)).trans (le_max_right ..)
  rcases le_total (A.color q) j with h|h
  · exact ⟨a+1,Nat.succ_lt_succ lt,hit.trans (max_eq_right h).symm⟩
  exact ⟨0,by omega,(max_eq_left h).symm⟩

theorem product_exact (l : List (Symbol Q)) (ne : l ≠ []) (w : ℕ → Symbol Q)
    (matchWord : ∀ i (hi : i < l.length), l[i] = w i) :
    composite A l = traversal A w l.length := by
  induction l generalizing w with
  | nil => contradiction
  | cons c l ih =>
    have h : c = w 0 := matchWord 0 (by simp)
    cases l with
    | nil => rw [composite,h];exact (one A w).symm
    | cons d l =>
      have rest := ih (by simp) (shift w 1) (fun i hi => by
        simpa only [List.getElem_cons_succ,shift,Nat.add_comm 1 i] using matchWord (i+1) (Nat.succ_lt_succ hi))
      rw [composite,h,rest]
      exact (more A w (d::l).length (by simp)).symm

theorem criterion [Finite Q] (l : List (Symbol Q)) (ne : l ≠ [])
    (real : ∀ c ∈ l, ∃ t, prof A t = c.2) (q : Q) :
    q ∈ periodicValue A (repeatWord l ne) ↔ EvenLoop (composite A l) q := by
  let w := repeatWord l ne
  have pos := List.length_pos_iff.mpr ne
  choose s hs using fun i => real (w i) (List.getElem_mem ..)
  have per (i) : w (i+l.length) = w i := by simp [w,repeatWord]
  have prod := product_exact A l ne w (fun i hi => by simp [w,repeatWord,Nat.mod_eq_of_lt hi])
  have e : prof A ∘ s = Prod.snd ∘ w := funext hs
  rw [prod,periodic_eq A w s hs,period A _ _ _ _ pos (fun i => by
    simp only [comp_apply,hs,per,and_self])]
  rw [e]
  rfl

end Summary
end UPTA
