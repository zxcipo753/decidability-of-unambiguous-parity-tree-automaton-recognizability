module
public import UPTA.Sections

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


variable [DecidableEq I] {A : Aut S Q} {F : Set (VectorOf I Q)} {x y : VectorOf I Q}

def Step (A : Aut S Q) (F : Set (VectorOf I Q)) (x y : VectorOf I Q) :=
  ∀ i, Adj A (SectionAt F x i) (x i) (y i)

def InBox (A : Aut S Q) (F : Set (VectorOf I Q)) (x y : VectorOf I Q) :=
  ∀ i, y i ∈ Box A F x i

structure SectionLaw (A : Aut S Q) (F : Set (VectorOf I Q)) : Prop where
  good : ∀ x ∈ F, ∀ i, Admissible A (SectionAt F x i)
  move : ∀ x ∈ F, ∀ y, Step A F x y → y ∈ F

theorem same_section (F : Set (VectorOf I Q)) (x : VectorOf I Q) (i) (u) :
    SectionAt F (update x i u) i = SectionAt F x i := by
  ext z
  simp only [SectionAt,mem_ofPred_eq,update_idem]

variable [Finite Q]

theorem transport (law : SectionLaw A F) (h : x ∈ F) (e : Step A F x y) (i : I) :
    Box A F x i ⊆ SectionAt F y i := by
  intro s p
  change Reach (Adj A (SectionAt F x i)) (x i) s at p
  have aux (b) (r : Reach (Adj A (SectionAt F x i)) (x i) b) :
      update x i b ∈ F ∧ ∀ j, j ≠ i → Adj A (SectionAt F (update x i b) j) (x j) (y j) := by
    induction r with
    | refl => rw [update_eq_self];exact ⟨h,fun j _ => e j⟩
    | @tail a b _ ab ih =>
      have hb : update x i b ∈ F := ab.2.1
      refine ⟨hb,fun j ne => neighbors (law.good _ ih.1 j) (law.good _ hb j) ?_ (ih.2 j ne)⟩
      intro z edge
      apply law.move _ ih.1
      intro k
      by_cases m : k = j
      · subst k; rw [update_self,update_of_ne ne];exact edge
      rw [update_of_ne m]
      by_cases n : k = i
      · subst k; rw [same_section,update_self,update_self];exact ab
      rw [update_of_ne n,update_of_ne n]
      apply adjacent_self (law.good _ ih.1 k)
      simpa only [update_of_ne n] using section_mem ih.1 k
  obtain ⟨hs,hj⟩ := aux _ p
  apply law.move _ hs
  intro j
  by_cases ne : j = i
  · subst j
    rw [update_self,update_self,same_section]
    exact adjacent_self (law.good _ h i) hs
  rw [update_of_ne ne,update_of_ne ne]
  exact hj _ ne

theorem step_inclusion (law : SectionLaw A F) (h : x ∈ F) (e : Step A F x y) (i : I) :
    Box A F x i ⊆ Box A F y i ∧ Adj A (SectionAt F y i) (y i) (x i) := by
  have a := law.good _ h i
  have b := law.good _ (law.move _ h _ e) i
  have sub := transport law h e i
  have mem : y i ∈ Box A F x i := ReflTransGen.single (e i)
  exact ⟨atom_inside sub b (components a (section_mem h i)).1 mem,
    (neighbors a b (fun _ edge => sub (ReflTransGen.single edge)) (e i)).symm⟩

theorem stable_step (law : SectionLaw A F) (h : x ∈ F) (e : Step A F x y) :
    y ∈ F ∧ Box A F x = Box A F y := by
  have g := law.move x h y e
  have back : Step A F y x := fun i => (step_inclusion law h e i).2
  exact ⟨g,funext fun i => Subset.antisymm (step_inclusion law h e i).1
    (step_inclusion law g back i).1⟩

def InSteps {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0,a,b => a = b
  | n+1,a,b => a = b ∨ ∃ c, R a c ∧ InSteps R n c b

theorem finite_steps {X : Type} {R : X → X → Prop} {a b : X} (r : Reach R a b) :
    ∃ n, ∀ m ≥ n, InSteps R m a b := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,by rintro (_|m) _;exact rfl;exact Or.inl rfl⟩
  | head e _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|m) p
    · omega
    exact Or.inr ⟨_,e,h m (by omega)⟩

theorem all_steps (law : SectionLaw A F) (h : x ∈ F) (n : ℕ)
    (p : ∀ i, InSteps (Adj A (SectionAt F x i)) n (x i) (y i)) :
    y ∈ F ∧ Box A F x = Box A F y := by
  induction n generalizing x with
  | zero =>
    have e : x = y := funext p
    subst y;exact ⟨h,rfl⟩
  | succ n ih =>
    have next (i) : ∃ z, Adj A (SectionAt F x i) (x i) z ∧
        InSteps (Adj A (SectionAt F x i)) n z (y i) := by
      rcases p i with eq|step
      · refine ⟨_,adjacent_self (law.good _ h i) (section_mem h i),?_⟩
        cases n
        · exact eq
        exact Or.inl eq
      exact step
    choose z e path using next
    obtain ⟨hz,eq⟩ := stable_step law h (y := z) e
    have trans (i) : InSteps (Adj A (SectionAt F z i)) n (z i) (y i) := by
      have aux (m a) (ha : a ∈ Box A F x i)
          (r : InSteps (Adj A (SectionAt F x i)) m a (y i)) :
          InSteps (Adj A (SectionAt F z i)) m a (y i) := by
        induction m generalizing a with
        | zero => exact r
        | succ k rec =>
          rcases r with g|⟨b,ab,s⟩
          · exact Or.inl g
          have g := neighbors (law.good _ h i) (law.good _ hz i)
            (fun _ edge => transport law h (y := z) e i (ReflTransGen.tail ha edge)) ab
          exact Or.inr ⟨b,g,rec _ (ReflTransGen.tail ha ab) s⟩
      exact aux n _ (ReflTransGen.single (e i)) (path i)
    obtain ⟨g,b⟩ := ih hz trans
    exact ⟨g,eq.trans b⟩

theorem substitute {H : Cut I} {t : Tree S} {D : Symbols Q}
    (a : Admissible A D) (h : x ∈ Surface A H t D) (p : InBox A (Surface A H t D) x y) :
    y ∈ Surface A H t D ∧ Box A (Surface A H t D) x = Box A (Surface A H t D) y := by
  classical
  let F := Surface A H t D
  have law : SectionLaw A F := ⟨fun _ g i => (onehole a g i).1,fun _ g _ e => one_step a g e⟩
  let J := {z : Symbols Q × Set Q × Set Q // Reach (Adj A z.1) z.2.1 z.2.2}
  let j : I → J := fun i => ⟨(SectionAt F x i,x i,y i),p i⟩
  choose n hn using fun z : J => finite_steps z.property
  let := Fintype.ofFinite J
  exact all_steps law h (Finset.univ.sup n) (fun i =>
    hn (j i) _ (Finset.le_sup (Finset.mem_univ (j i))))

theorem box_partition {H : Cut I} {t : Tree S} {D : Symbols Q}
    (a : Admissible A D) (h : x ∈ Surface A H t D) (k : y ∈ Surface A H t D) :
    Box A (Surface A H t D) x = Box A (Surface A H t D) y ↔
    ∃ z, InBox A (Surface A H t D) x z ∧ InBox A (Surface A H t D) y z := by
  constructor
  · intro e;exact ⟨y,fun i => by rw [e];exact own ..,fun _ => own ..⟩
  rintro ⟨z,b,c⟩
  exact (substitute a h b).2.trans (substitute a k c).2.symm

end UPTA

