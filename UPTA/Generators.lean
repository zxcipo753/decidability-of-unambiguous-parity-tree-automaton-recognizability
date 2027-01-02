module
public import UPTA.Erasure
public import UPTA.Decision

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

structure Generator (S : Type) where
  V : Type
  [finite : Fintype V]
  start : V
  step : V → Bool → V
  out : V → S

attribute [instance] Generator.finite

namespace Generator
variable (G : Generator S)

def tree := G.out ∘ grow G.start G.step

theorem regular : Regular G.tree := grow_regular G.start G.step G.out

theorem finite_graph {t : Tree S} : Regular t ↔ ∃ g : Generator S, g.tree = t := by
  constructor
  · intro h
    let V := ↥(range (cone t))
    let : Fintype V := h.fintype
    let x : V := ⟨t,[],cone_root t⟩
    let step : V → Bool → V := fun u d => ⟨cone u.val [d],by
      obtain ⟨u,v,rfl⟩ := u
      exact ⟨_,(subcone t v [d]).symm⟩⟩
    let g : Generator S := ⟨V,x,step,fun u => u.val []⟩
    have e (v) : (grow x step v).val = cone t v := by
      induction v with
      | nil => exact (cone_root t).symm
      | cons d v ih =>
        change cone (grow x step v).val [d] = _
        rw [ih,subcone];rfl
    refine ⟨g,funext fun v => ?_⟩
    exact congrFun (e v) []
  rintro ⟨g,rfl⟩
  exact g.regular

def scene : Scene S G.V := ⟨G.start,G.step,fun v a => a = G.out v⟩

def test [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {n}
    (A : Program Bool S Q n) (q : Q) :=
  checkScene A G.scene (fun v a => decide (a = G.out v)) q

theorem test_iff [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {n}
    (A : Program Bool S Q n) (q : Q) : G.test A q = true ↔ q ∈ prof A.aut G.tree := by
  rw [test,checkScene_iff A G.scene (fun v a => decide (a = G.out v)) (fun _ _ => decide_eq_true_iff ..)]
  exact ⟨fun ⟨t,h,g⟩ => (show t = G.tree from funext h) ▸ g,fun g => ⟨_,fun _ => rfl,g⟩⟩

theorem attach (H : Generator S) (v : Addr) (f : H.V → G.V)
    (e : grow G.start G.step v = f H.start)
    (st : ∀ p d, G.step (f p) d = f (H.step p d))
    (lab : ∀ p, G.out (f p) = H.out p) :
    cone G.tree v = H.tree := by
  have eq (u : Addr) : grow G.start G.step (u ++ v) = f (grow H.start H.step u) := by
    induction u with
    | nil => exact e
    | cons d u ih => rw [List.cons_append,grow,ih,st];rfl
  funext u
  exact (congrArg G.out (eq u)).trans (lab _)

def uniform (a : S) : Generator S := ⟨Unit,(),fun _ _ => (),fun _ => a⟩

def binary (g : Bool → Generator Bool) : Generator Bool where
  V := Option (Σ d, (g d).V)
  start := none
  step q d := match q with
    | none => some ⟨d,(g d).start⟩
    | some ⟨b,v⟩ => some ⟨b,(g b).step v d⟩
  out q := match q with
    | none => false
    | some ⟨b,v⟩ => (g b).out v

theorem binary_tree (g : Bool → Generator Bool) :
    (binary g).tree = fork false (fun b => (g b).tree) := by
  have eq (d) : cone (binary g).tree [d] = (g d).tree :=
    attach _ _ _ (fun v => some ⟨d,v⟩) rfl (fun _ _ => rfl) (fun _ => rfl)
  rw [← fork_eta (binary g).tree]
  simp only [eq]
  rfl

abbrev Token := Bool × Generator Bool
def residue (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def circular (n) (w : Fin (n+1) → Token) : Generator Bool where
  V := Fin (n+1) ⊕ (Σ i, (w i).2.V)
  start := .inl (residue n 0)
  step q d := match q with
    | .inl i => if d = (w i).1 then .inl (residue n (i.val+1))
      else .inr ⟨i,(w i).2.start⟩
    | .inr ⟨i,v⟩ => .inr ⟨i,(w i).2.step v d⟩
  out q := match q with
    | .inl _ => false
    | .inr ⟨i,v⟩ => (w i).2.out v

theorem circular_tree (n) (w : Fin (n+1) → Token) :
    (circular n w).tree = ray (fun i => (w (residue n i)).1) (fun _ => false)
      (fun i => (w (residue n i)).2.tree) := by
  let d := fun i => (w (residue n i)).1
  let G := circular n w
  have eq (i) : grow G.start G.step (nodes d i) = .inl (residue n i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nodes,grow,ih]
      have e : residue n ((residue n i).val+1) = residue n (i+1) :=
        Fin.ext (Nat.mod_add_mod _ _ _)
      change (if d i = d i then _ else _) = _
      erw [ite_eq_left rfl,e]
  apply (sides d).ext
  · intro v h
    obtain ⟨i,rfl⟩ := sides_out h
    rw [ray_node]
    change G.out (grow G.start G.step (nodes d i)) = _
    rw [eq];rfl
  intro i
  change cone G.tree (side d i) = cone (ray d _ _) (side d i)
  rw [ray_side]
  refine G.attach (w (residue n i)).2 _ (fun v => .inr ⟨residue n i,v⟩)
    ?_ (fun _ _ => rfl) (fun _ => rfl)
  rw [side,grow,eq]
  change (if (!d i) = d i then _ else _) = _
  erw [ite_eq_right (by simp : ¬(!d i) = d i)]

end Generator
end UPTA

