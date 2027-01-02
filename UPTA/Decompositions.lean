module
public import UPTA.Sections

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


variable {A : Aut S Q} {D E : Symbols Q} {x y : Set Q}

-- A finite indexed partition can have unused indices. Discard them when
-- quantifying over partitions into nonempty languages.
def Partition.used {L : Language S} (p : Partition L) : Partition L where
  Index := {i // (p.cell i).Nonempty}
  cell i := p.cell i
  good i := p.good i
  cover t := by
    rw [p.cover]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i,t,h⟩,h⟩,fun ⟨i,h⟩ => ⟨i,h⟩⟩
  disjoint t i j a b := Subtype.ext (p.disjoint t i j a b)

theorem adj_nonempty :
    Adj A D x y ↔ x ∈ D ∧ y ∈ D ∧
      ∀ p : Partition (fiber A D), (∀ i, (p.cell i).Nonempty) → MeetsBoth A p x y := by
  refine ⟨fun h => ⟨h.1,h.2.1,fun p _ => h.2.2 p⟩,?_⟩
  rintro ⟨a,b,h⟩
  refine ⟨a,b,fun p => ?_⟩
  obtain ⟨i,t,u,e⟩ := h p.used (fun i => i.property)
  exact ⟨i.val,t,u,e⟩

def AdmissiblePartition (A : Aut S Q) (D : Symbols Q) (P : Set (Symbols Q)) :=
  (∀ E ∈ P, E ⊆ D ∧ E.Nonempty ∧ Admissible A E) ∧
  ∀ x ∈ D, ∃! E, E ∈ P ∧ x ∈ E

def Parts (A : Aut S Q) (D : Symbols Q) : Set (Symbols Q) := {E | ∃ x ∈ D, Block A D x = E}

theorem parts_partition [Finite Q] (a : Admissible A D) : AdmissiblePartition A D (Parts A D) := by
  constructor
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨block_inside h,⟨x,own ..⟩,(components a h).1.2.1⟩
  intro x h
  refine ⟨_,⟨⟨x,h,rfl⟩,own ..⟩,?_⟩
  rintro _ ⟨⟨y,_,rfl⟩,g⟩
  exact (block_eq g).symm

theorem AdmissiblePartition.complement [Finite Q] {P : Set (Symbols Q)}
    (b : AdmissiblePartition A D P) (e : E ∈ P) : Admissible A (D \ E) := by
  let J := {F // F ∈ P ∧ F ≠ E}
  have dis {x} (F : J) (hx : x ∈ F.val) : x ∉ E :=
    fun g => F.property.2 ((b.2 x ((b.1 _ F.property.1).1 hx)).unique ⟨F.property.1,hx⟩ ⟨e,g⟩)
  constructor
  · intro x h
    obtain ⟨F,⟨hF,hx⟩,_⟩ := b.2 _ h.1
    exact (b.1 _ hF).2.2.1 hx
  have eq : fiber A (D \ E) = {t | ∃ F : J, t ∈ fiber A F.val} := by
    ext t
    constructor
    · intro h
      obtain ⟨F,⟨hF,hx⟩,_⟩ := b.2 _ h.1
      exact ⟨⟨F,hF,fun k => h.2 (k ▸ hx)⟩,hx⟩
    rintro ⟨F,h⟩
    exact ⟨(b.1 _ F.property.1).1 h,dis F h⟩
  rw [eq]
  apply unamb_union (fun F : J => fiber A F.val) (fun F => (b.1 _ F.property.1).2.2.2)
  intro t F G h k
  exact Subtype.ext ((b.2 _ ((b.1 _ F.property.1).1 h)).unique ⟨F.property.1,h⟩ ⟨G.property.1,k⟩)

theorem finest [Finite Q] (a : Admissible A D) :
    AdmissiblePartition A D (Parts A D) ∧
    ∀ P, AdmissiblePartition A D P → ∀ E ∈ Parts A D, ∃ F ∈ P, E ⊆ F := by
  refine ⟨parts_partition a,?_⟩
  rintro P b _ ⟨x,h,rfl⟩
  obtain ⟨F,⟨e,g⟩,_⟩ := b.2 x h
  exact ⟨F,e,(components a h).2 F (b.1 F e).1 (b.1 F e).2.2 (b.complement e) g⟩

theorem indecomposable [Finite Q] (a : Admissible A D) (ne : D.Nonempty) :
    Atom A D ↔ ∀ P, AdmissiblePartition A D P → ∀ E ∈ P, E = D := by
  constructor
  · exact fun h _ b _ e => h.2.2 _ (b.1 _ e).1 (b.1 _ e).2.2 (b.complement e) (b.1 _ e).2.1
  intro h
  obtain ⟨x,hx⟩ := ne
  have e := h _ (parts_partition a) _ ⟨x,hx,rfl⟩
  exact e ▸ (components a hx).1

variable {H : Cut I} {t : Tree S} [DecidableEq I]

theorem entering_states {v : VectorOf I Q} (a : Admissible A D) (g : v ∈ Surface A H t D)
    (i : I) [Finite R] (B : Aut S R) (u : UAut B) (all : ∀ q, Retained B q)
    (eq : Lang B = fiber A D) :
    Admissible A (SectionAt (Surface A H t D) v i) ∧
    (range (fun b : {b : I → Tree S // ∀ j, j ≠ i → prof A (b j) = v j} =>
      enters B H t i b.val)).Finite ∧
    ∀ b : I → Tree S, (∀ j, j ≠ i → prof A (b j) = v j) →
      StatePartition B (enters B H t i b) (fiber A (SectionAt (Surface A H t D) v i)) ∧
      ∀ q ∈ enters B H t i b, Unamb (stateLang B q) ∧ (stateLang B q).Nonempty := by
  have st : Statewise B := by
    intro q t r s i j h k
    exact (insert_success (all q) i h).2 u i j h k
  refine ⟨(onehole a g i).1,Set.toFinite _,fun b hb => ⟨?_,?_⟩⟩
  · obtain ⟨c,h,_⟩ := g
    have matchAll : ∀ j, prof A (update b i (c i) j) = v j := by
      intro j
      by_cases m : j = i
      · subst j;rw [update_self,h]
      rw [update_of_ne m];exact hb _ m
    simpa only [enters,update_idem] using
      (entering_partition (H := H) (t := t) u eq i _ matchAll)
  rintro q ⟨w,r,_,s,rfl⟩
  exact ⟨state_unamb st _,_,s.mem _⟩

end UPTA
