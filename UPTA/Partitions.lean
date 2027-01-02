module
public import UPTA.Unions

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


theorem unamb_inters [Finite I] (L : Language S) (u : Unamb L)
    (C : I → Language S) (h : ∀ i, Unamb (C i)) :
    Unamb {t | t ∈ L ∧ ∀ i, t ∈ C i} := by
  classical
  have inter (s : Finset I) : Unamb {t | t ∈ L ∧ ∀ i ∈ s, t ∈ C i} := by
    induction s using Finset.induction_on with
    | empty => simpa using u
    | @insert i s _ ih =>
      convert (h i).inter ih using 1
      ext t; simp; tauto
  let := Fintype.ofFinite I
  simpa using inter Finset.univ

structure Partition (L : Language S) where
  Index : Type
  [finite : Finite Index]
  cell : Index → Language S
  good : ∀ i, Unamb (cell i)
  cover : ∀ t, t ∈ L ↔ ∃ i, t ∈ cell i
  disjoint : ∀ t i j, t ∈ cell i → t ∈ cell j → i = j

attribute [instance] Partition.finite

namespace Partition
variable {L M : Language S}

def singlePart (h : Unamb L) : Partition L :=
  ⟨Unit,fun _ => L,fun _ => h,fun _ => ⟨fun a => ⟨(),a⟩,fun ⟨_,a⟩ => a⟩,fun _ _ _ _ _ => rfl⟩

theorem subset (P : Partition L) (i) : P.cell i ⊆ L :=
  fun _ h => (P.cover _).mpr ⟨i,h⟩

theorem good_all (P : Partition L) : Unamb L := by
  rw [show L = {t | ∃ i, t ∈ P.cell i} from Set.ext P.cover]
  exact unamb_union _ P.good P.disjoint

def common [Finite I] (h : Unamb L) (p : I → Partition L) : Partition L where
  Index := ∀ i, (p i).Index
  cell x := {t | t ∈ L ∧ ∀ i, t ∈ (p i).cell (x i)}
  good x := unamb_inters L h _ (fun i => (p i).good (x i))
  cover t := by
    constructor
    · intro a
      choose f e using fun i => ((p i).cover t).mp a
      exact ⟨f,a,e⟩
    exact fun ⟨_,a,_⟩ => a
  disjoint t _ _ a b := funext fun i => (p i).disjoint t _ _ (a.2 i) (b.2 i)

def restrict (h : Unamb L) (e : L ⊆ M) (p : Partition M) : Partition L where
  Index := p.Index
  cell i := L ∩ p.cell i
  good i := h.inter (p.good i)
  cover t := by
    constructor
    · intro a
      obtain ⟨i,b⟩ := (p.cover t).mp (e a)
      exact ⟨i,a,b⟩
    exact fun ⟨_,a,_⟩ => a
  disjoint t i j a b := p.disjoint t i j a.2 b.2

def refineBy (p : Partition L) (q : ∀ i, Partition (p.cell i)) : Partition L where
  Index := Σ i, (q i).Index
  cell x := (q x.1).cell x.2
  good x := (q x.1).good x.2
  cover t := by
    rw [p.cover]
    exact ⟨fun ⟨i,h⟩ => by obtain ⟨j,a⟩ := ((q i).cover t).mp h;exact ⟨⟨i,j⟩,a⟩,
      fun ⟨x,h⟩ => ⟨x.1,(q x.1).subset _ h⟩⟩
  disjoint := by
    rintro t ⟨i,a⟩ ⟨j,b⟩ u v
    have e := p.disjoint t i j ((q i).subset a u) ((q j).subset b v)
    subst j
    exact congrArg (Sigma.mk i) ((q i).disjoint t a b u v)

theorem subcollection (p : Partition L) (sub : M ⊆ L)
    (sat : ∀ i t u, t ∈ p.cell i → u ∈ p.cell i → t ∈ M → u ∈ M) : Unamb M := by
  let J := {i // p.cell i ⊆ M}
  have eq : M = {t | ∃ i : J, t ∈ p.cell i.val} := by
    ext t
    constructor
    · intro a
      obtain ⟨i,g⟩ := (p.cover _).mp (sub a)
      exact ⟨⟨i,fun u b => sat _ _ _ g b a⟩,g⟩
    exact fun ⟨i,g⟩ => i.property g
  rw [eq]
  exact unamb_union (fun i : J => p.cell i.val) (fun i => p.good i)
    (fun t i j a b => Subtype.ext (p.disjoint t i j a b))

end Partition

abbrev Symbols (Q : Type) := Set (Set Q)
def fiber (A : Aut S Q) (D : Symbols Q) : Language S := {t | prof A t ∈ D}
def Real (A : Aut S Q) : Symbols Q := range (prof A)
def Admissible (A : Aut S Q) (D : Symbols Q) := D ⊆ Real A ∧ Unamb (fiber A D)

variable {A : Aut S Q} {D E : Symbols Q} {x y : Set Q}

def MeetsBoth (A : Aut S Q) (p : Partition (fiber A D)) (x y : Set Q) :=
  ∃ i t u, t ∈ p.cell i ∧ u ∈ p.cell i ∧ prof A t = x ∧ prof A u = y

def Adj (A : Aut S Q) (D : Symbols Q) (x y : Set Q) :=
  x ∈ D ∧ y ∈ D ∧ ∀ p : Partition (fiber A D), MeetsBoth A p x y

theorem Adj.symm (h : Adj A D x y) : Adj A D y x := by
  refine ⟨h.2.1,h.1,fun p => ?_⟩
  obtain ⟨i,t,u,a,b,e,f⟩ := h.2.2 p
  exact ⟨i,u,t,b,a,f,e⟩

theorem adjacent_self (h : Admissible A D) (a : x ∈ D) : Adj A D x x := by
  obtain ⟨t,rfl⟩ := h.1 a
  refine ⟨a,a,fun p => ?_⟩
  obtain ⟨i,g⟩ := (p.cover _).mp a
  exact ⟨i,t,t,g,g,rfl,rfl⟩

theorem clique [Finite Q] (h : Admissible A D) :
    ∃ p : Partition (fiber A D), ∀ i t u, t ∈ p.cell i → u ∈ p.cell i →
      Adj A D (prof A t) (prof A u) := by
  classical
  let J := {z : Set Q × Set Q // ∃ p : Partition (fiber A D), ¬MeetsBoth A p z.1 z.2}
  choose v bad using fun j : J => j.property
  let P := Partition.common h.2 v
  refine ⟨P,fun i t u a b => ⟨a.1,b.1,fun p => ?_⟩⟩
  by_contra no
  let j : J := ⟨(prof A t,prof A u),p,no⟩
  exact bad j ⟨_,t,u,a.2 j,b.2 j,rfl,rfl⟩

theorem neighbors [Finite Q] (h : Admissible A D) (_g : Admissible A E)
    (sub : ∀ z, Adj A D x z → z ∈ E) (e : Adj A D x y) : Adj A E x y := by
  classical
  obtain ⟨p,c⟩ := clique h
  refine ⟨sub _ (adjacent_self h e.1),sub _ e,fun q => ?_⟩
  let R := fun i => if m : p.cell i ⊆ fiber A E then Partition.restrict (p.good i) m q
    else Partition.singlePart (p.good i)
  obtain ⟨⟨i,j⟩,t,u,a,b,rfl,rfl⟩ := e.2.2 (p.refineBy R)
  have atp := (R i).subset j a
  have sub' : p.cell i ⊆ fiber A E := fun v b => sub _ (c i _ _ atp b)
  have ex : ∃ k, t ∈ (R i).cell k ∧ u ∈ (R i).cell k := ⟨j,a,b⟩
  have eq : R i = Partition.restrict (p.good i) sub' q := by
    unfold R
    exact dite_eq_left sub'
  rw [eq] at ex
  obtain ⟨k,s,v⟩ := ex
  exact ⟨k,t,u,s.2,v.2,rfl,rfl⟩

end UPTA

