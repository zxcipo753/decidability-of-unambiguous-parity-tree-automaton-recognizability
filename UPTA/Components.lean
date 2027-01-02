module
public import UPTA.Partitions

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


variable {A : Aut S Q} {D E : Symbols Q} {x y z : Set Q}

def Block (A : Aut S Q) (D : Symbols Q) (x : Set Q) : Symbols Q :=
  {y | Reach (Adj A D) x y}

def Atom (A : Aut S Q) (D : Symbols Q) := D.Nonempty ∧ Admissible A D ∧
  ∀ E ⊆ D, Admissible A E → Admissible A (D \ E) → E.Nonempty → E = D

theorem Admissible.inter (a : Admissible A D) (b : Admissible A E) :
    Admissible A (D ∩ E) := ⟨fun _ h => a.1 h.1,a.2.inter b.2⟩

theorem own (A : Aut S Q) (D : Symbols Q) (x : Set Q) : x ∈ Block A D x := ReflTransGen.refl
theorem walk_flip (h : y ∈ Block A D x) : x ∈ Block A D y := by
  change Reach (Adj A D) x y at h
  induction h with
  | refl => exact own ..
  | tail _ a ih => exact ReflTransGen.head a.symm ih

theorem walk_join (a : y ∈ Block A D x) (b : z ∈ Block A D y) : z ∈ Block A D x :=
  ReflTransGen.trans a b

theorem block_inside (hx : x ∈ D) : Block A D x ⊆ D := by
  intro y h
  change Reach (Adj A D) x y at h
  cases h with
  | refl => exact hx
  | tail _ e => exact e.2.1

theorem block_eq (h : y ∈ Block A D x) : Block A D y = Block A D x :=
  Subset.antisymm (fun _ => walk_join h) (fun _ => walk_join (walk_flip h))

theorem crossing (a : Admissible A E) (b : Admissible A (D \ E)) (s : E ⊆ D)
    (hx : x ∈ E) (h : Adj A D x y) : y ∈ E := by
  let P : Partition (fiber A D) := {
    Index := Bool
    cell := pair (fiber A E) (fiber A (D \ E))
    good := by rintro (_|_);exact a.2;exact b.2
    cover := by
      intro t
      constructor
      · intro ht
        by_cases k : prof A t ∈ E
        · exact ⟨false,k⟩
        exact ⟨true,ht,k⟩
      rintro ⟨(_|_),ht⟩
      · exact s ht
      exact ht.1
    disjoint := by
      rintro t (_|_) (_|_) u v
      · rfl
      · exact (v.2 u).elim
      · exact (u.2 v).elim
      rfl }
  obtain ⟨(_|_),t,u,k,l,rfl,rfl⟩ := h.2.2 P
  · exact l
  exact (k.2 hx).elim

theorem no_split (a : Admissible A E) (b : Admissible A (D \ E)) (s : E ⊆ D)
    (hx : x ∈ E) : Block A D x ⊆ E := by
  intro y e
  change Reach (Adj A D) x y at e
  induction e with
  | refl => exact hx
  | tail _ step ih => exact crossing a b s ih step

theorem component_cut [Finite Q] (a : Admissible A D) (hx : x ∈ D) :
    Admissible A (Block A D x) ∧ Admissible A (D \ Block A D x) := by
  obtain ⟨p,c⟩ := clique a
  have sub : Block A D x ⊆ D := block_inside hx
  refine ⟨⟨sub.trans a.1,p.subcollection (fun _ => @sub _) ?_⟩,
    ⟨fun _ h => a.1 h.1,p.subcollection (fun _ h => h.1) ?_⟩⟩
  · intro i t u ht hu h
    exact ReflTransGen.tail h (c i t u ht hu)
  intro i t u ht hu h
  exact ⟨p.subset i hu,fun he => h.2 (ReflTransGen.tail he (c i u t hu ht))⟩

theorem atom_inside [Finite Q] (s : E ⊆ D) (a : Admissible A D) (b : Atom A E)
    (hx : x ∈ E) : E ⊆ Block A D x := by
  obtain ⟨c,d⟩ := component_cut a (s hx)
  have diff : E \ (E ∩ Block A D x) = E ∩ (D \ Block A D x) := by
    ext z
    exact ⟨fun h => ⟨h.1,s h.1,fun g => h.2 ⟨h.1,g⟩⟩,fun h => ⟨h.1,fun g => h.2.2 g.2⟩⟩
  have eq := b.2.2 _ inter_subset_left (b.2.1.inter c)
    (by rw [diff]; exact b.2.1.inter d) ⟨x,hx,own ..⟩
  exact fun z h => (show z ∈ E ∩ Block A D x by rw [eq]; exact h).2

theorem components [Finite Q] (a : Admissible A D) (hx : x ∈ D) :
    Atom A (Block A D x) ∧
    ∀ E ⊆ D, Admissible A E → Admissible A (D \ E) → x ∈ E → Block A D x ⊆ E := by
  have main : Atom A (Block A D x) := by
    refine ⟨⟨x,own ..⟩,(component_cut a hx).1,?_⟩
    rintro E s g h ⟨z,hz⟩
    apply Subset.antisymm s
    intro y hy
    have walk : Reach (Adj A D) z y := walk_join (walk_flip (s hz)) hy
    have aux : ∀ w, Reach (Adj A D) z w → w ∈ E := by
      intro w p
      induction p with
      | refl => exact hz
      | @tail u v p e ih =>
        have sub (k) (r : Adj A D u k) : k ∈ Block A D x :=
          ReflTransGen.tail (s ih) r
        exact crossing g h s ih (neighbors a (component_cut a hx).1 sub e)
    exact aux y walk
  exact ⟨main,fun _ s g h i => no_split g h s i⟩

end UPTA

