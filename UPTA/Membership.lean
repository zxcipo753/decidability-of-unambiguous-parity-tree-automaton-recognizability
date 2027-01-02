module
public import Mathlib.Data.Set.Finite.Range
public import UPTA.Rays
public import Parity.Inclusion

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

def grow {V : Type} (start : V) (step : V → Bool → V) : Tree V
  | [] => start
  | d::v => step (grow start step v) d

def Regular (t : Tree S) := (range (cone t)).Finite

theorem grow_regular {V : Type} [Finite V] (i : V) (step : V → Bool → V)
    (label : V → S) : Regular (label ∘ grow i step) := by
  refine (Set.finite_range (fun x => label ∘ grow x step)).subset ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨grow i step v,funext fun w => congrArg label ?_⟩
  induction w with
  | nil => rfl
  | cons d w ih => exact congrArg (fun x => step x d) ih

structure Scene (S V : Type) where
  start : V
  step : V → Bool → V
  allow : V → S → Prop

variable {V : Type}

def Fits (G : Scene S V) (t : Tree S) := ∀ v, G.allow (grow G.start G.step v) (t v)

def arena (A : Aut S Q) (G : Scene S V) : Contest (V × Q) (Q × S × (Bool → Q)) Bool where
  legal x a := a.1 = x.2 ∧ G.allow x.1 a.2.1 ∧ A.edge x.2 a.2.1 a.2.2
  next x a d := (G.step x.1 d,a.2.2 d)
  color a := A.color a.1
  result _ _ _ := none

theorem arena_bound {A : Aut S Q} {h : ℕ} (le : ∀ q, A.color q < h) (G : Scene S V) :
    GameCeiling (arena A G) h := fun _ a _ _ => le a.1

theorem force_tree {A : Aut S Q} {G : Scene S V} {q : Q}
    (h : FiniteForce (arena A G) true (G.start,q)) :
    ∃ t, Regular t ∧ Fits G t ∧ q ∈ prof A t := by
  obtain ⟨B,fin,z,ini⟩ := h
  have play (x : B.Z) : ∃ (a : Q × S × (Bool → Q)) (l : Bool → B.Z),
      (arena A G).legal (B.atPos x) a ∧
      ∀ d, B.edge x a d (l d) ∧ B.atPos (l d) = (arena A G).next (B.atPos x) a d := by
    obtain ⟨a,leg,st⟩ := B.act x
    have ok d : ∃ y, B.edge x a d y ∧ B.atPos y = (arena A G).next (B.atPos x) a d := by
      rcases st d with h|⟨_,u⟩
      · contradiction
      exact u
    choose l e using ok
    exact ⟨a,l,leg,e⟩
  choose a l leg path using play
  let u := grow z l
  let r := fun v => (B.atPos (u v)).2
  let t := (fun x => (a x).2.1) ∘ u
  have memory (v) : (B.atPos (u v)).1 = grow G.start G.step v := by
    induction v with
    | nil => exact congrArg Prod.fst ini
    | cons d v ih =>
      exact (congrArg Prod.fst (path (u v) d).2).trans (congrArg (fun x => G.step x d) ih)
  refine ⟨t,grow_regular z l _,fun v => ?_,r,congrArg Prod.snd ini,fun v => ?_,fun w bw => ?_⟩
  · rw [← memory]; exact (leg _).2.1
  · have e : (fun d => r (d::v)) = (a (u v)).2.2 :=
      funext fun d => congrArg Prod.snd (path (u v) d).2
    rw [e];exact (leg _).2.2
  choose d hd using bw.2
  have good := (B.forever (u ∘ w) (a ∘ u ∘ w) d (by
    intro j; simp only [comp_apply,hd]; exact (path _ _).1)).mpr rfl
  have e : ∀ x, (a x).1 = (B.atPos x).2 := fun x => (leg x).1
  simpa only [arena,comp_def,r,e] using good

theorem tree_force {A : Aut S Q} {G : Scene S V} {q : Q} {t : Tree S}
    (fit : Fits G t) (s : q ∈ prof A t) : CanForce (arena A G) true (G.start,q) := by
  obtain ⟨r,rfl,h,w⟩ := s
  let u := grow G.start G.step
  let a := fun v => (r v,t v,fun d => r (d::v))
  let E := fun v b d y => b = a v ∧ y = d::v
  refine ⟨⟨Addr,fun v => (u v,r v),E,?_,?_⟩,[],rfl⟩
  · intro v
    exact ⟨a v,⟨rfl,fit v,h v⟩,fun d => Or.inr ⟨rfl,d::v,⟨rfl,rfl⟩,rfl⟩⟩
  intro z b d e
  have eq : b = a ∘ z := funext fun j => (e j).1
  subst b
  exact iff_of_true (chain_win w (u := z) (fun j => ⟨_,(e j).2⟩)) rfl

theorem match_iff [Finite Q] [Finite V] (A : Aut S Q) (G : Scene S V) (q : Q) :
    FiniteForce (arena A G) true (G.start,q) ↔ ∃ t, Fits G t ∧ q ∈ prof A t := by
  classical
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite V
  obtain ⟨m,b⟩ := finite_ceiling A.color
  constructor
  · intro h
    obtain ⟨t,_,r,w⟩ := force_tree h
    exact ⟨t,r,w⟩
  rintro ⟨t,r,w⟩
  exact (finite_contest_determined (arena_bound (fun x => Nat.lt_succ_of_le (b x)) G) _).resolve_right
    (fun no => exclusive (tree_force r w) (forget_policy no))

theorem regular_witness [Finite Q] (A : Aut S Q) (ne : ∃ t, Lang A t) :
    ∃ t, Regular t ∧ Lang A t := by
  let G : Scene S Unit := ⟨(),fun _ _ => (),fun _ _ => True⟩
  obtain ⟨t,h⟩ := ne
  obtain ⟨v,r,_,e⟩ := force_tree ((match_iff A G A.start).mpr ⟨t,fun _ => trivial,lang_iff.mp h⟩)
  exact ⟨v,r,lang_iff.mpr e⟩

variable [Fintype Q] [DecidableEq Q] [Fintype S] [Fintype V] {h : ℕ}

def checkScene (A : Program Bool S Q h) (G : Scene S V)
    (allowed : V → S → Bool) (q : Q) :=
  computeParity (fun x a => decide (a.1 = x.2) && allowed x.1 a.2.1 && A.test x.2 a.2.1 a.2.2)
    h (arena A.aut G) (G.start,q)

theorem checkScene_iff (A : Program Bool S Q h) (G : Scene S V)
    (allowed : V → S → Bool) (ok : ∀ v a, allowed v a = true ↔ G.allow v a) (q : Q) :
    checkScene A G allowed q = true ↔ ∃ t, Fits G t ∧ q ∈ prof A.aut t := by
  rw [← match_iff]
  apply compute_iff (arena_bound A.bound G)
  intro x a
  simp only [arena,Bool.and_eq_true,decide_eq_true_eq,ok,A.correct,and_assoc]

end UPTA

