module
public import UPTA.Components

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open scoped Classical

abbrev VectorOf (I Q : Type) := I → Set Q

def SectionAt [DecidableEq I] (F : Set (VectorOf I Q)) (x : VectorOf I Q) (i : I) :
    Symbols Q := {s | update x i s ∈ F}

def Box [DecidableEq I] (A : Aut S Q) (F : Set (VectorOf I Q)) (x : VectorOf I Q) (i : I) :=
  Block A (SectionAt F x i) (x i)

def Surface (A : Aut S Q) (H : Cut I) (t : Tree S) (D : Symbols Q) :
    Set (VectorOf I Q) := {x | ∃ b, (∀ i, prof A (b i) = x i) ∧ H.fill t b ∈ fiber A D}

variable {A : Aut S Q} {H : Cut I} {t : Tree S} {D : Symbols Q} {x y : VectorOf I Q}

theorem same_fill {b c : I → Tree S} (h : ∀ i, prof A (b i) = prof A (c i)) :
    prof A (H.fill t b) = prof A (H.fill t c) :=
  H.grafting (fun _ o => (H.outside _ _ o).trans (H.outside _ _ o).symm)
    (fun i => by rw [H.filled,H.filled];exact h i)

theorem surface_iff {b : I → Tree S} (eq : ∀ i, prof A (b i) = x i) :
    x ∈ Surface A H t D ↔ H.fill t b ∈ fiber A D := by
  refine ⟨?_,fun g => ⟨b,eq,g⟩⟩
  rintro ⟨c,e,g⟩
  change prof A _ ∈ D
  rw [same_fill (c := c) (fun i => (eq i).trans (e i).symm)]
  exact g

theorem surface_real (a : x ∈ Surface A H t D) (i) : x i ∈ Real A := by
  obtain ⟨b,h,_⟩ := a
  exact ⟨_,h i⟩

def stateLang (B : Aut S R) (q : R) : Language S := {u | q ∈ prof B u}

theorem state_unamb {B : Aut S R} [Finite R] (s : Statewise B) (q) : Unamb (stateLang B q) :=
  ⟨R,inferInstance,{B with start := q},s q,funext fun _ => propext lang_iff⟩

variable [DecidableEq I]

theorem section_mem {F : Set (VectorOf I Q)} (a : x ∈ F) (i) : x i ∈ SectionAt F x i := by
  change update x i (x i) ∈ F
  simpa using a

def enters (B : Aut S R) (H : Cut I) (t : Tree S) (i : I) (b : I → Tree S) : Set R :=
  {q | ∃ u r, r [] = B.start ∧ Success B (H.fill t (update b i u)) r ∧ r (H.atNode i) = q}

theorem enter_splice {B : Aut S R} {i : I} {b : I → Tree S} {q : R} {v : Tree S}
    (h : q ∈ enters B H t i b) (g : v ∈ stateLang B q) :
    ∃ r, r [] = B.start ∧ Success B (H.fill t (update b i v)) r ∧ r (H.atNode i) = q := by
  obtain ⟨u,r,e,h,rfl⟩ := h
  obtain ⟨l,a,c⟩ := g
  let J := single (H.atNode i)
  have out (w) (o : ¬J.Inside w) : H.fill t (update b i v) w = H.fill t (update b i u) w := by
    by_cases hj : H.Inside w
    · obtain ⟨j,z,rfl⟩ := hj
      have n : j ≠ i := by rintro rfl;exact o ⟨(),z,rfl⟩
      rw [H.inside,H.inside,update_of_ne n,update_of_ne n]
    rw [H.outside _ _ hj,H.outside _ _ hj]
  have f := J.graft h out (fun _ => l) (fun _ => a) (by
    intro j
    change Success B (cone _ (H.atNode i)) l
    rw [H.filled,update_self];exact c)
  exact ⟨_,f.1.trans e,f.2,(congrFun (J.filled r (fun _ => l) ()) []).trans a⟩

def StatePartition (B : Aut S R) (K : Set R) (L : Language S) :=
  (∀ t, t ∈ L ↔ ∃ q ∈ K, t ∈ stateLang B q) ∧
  (∀ t q r, q ∈ K → r ∈ K → t ∈ stateLang B q → t ∈ stateLang B r → q = r)

theorem entering_partition {B : Aut S R} (u : UAut B) (e : Lang B = fiber A D)
    (i : I) (b : I → Tree S) (eq : ∀ j, prof A (b j) = x j) :
    StatePartition B (enters B H t i b) (fiber A (SectionAt (Surface A H t D) x i)) := by
  have iff (v : Tree S) : prof A v ∈ SectionAt (Surface A H t D) x i ↔
      Lang B (H.fill t (update b i v)) := by
    rw [e]
    apply surface_iff
    intro j
    by_cases n : j = i
    · subst j; simp
    simp only [update_of_ne n,eq]
  constructor
  · intro v
    rw [show v ∈ fiber A (SectionAt (Surface A H t D) x i) ↔ _ from iff v]
    constructor
    · rintro ⟨r,⟨k,g⟩,w⟩
      have good : Success B (H.fill t (update b i v)) r := ⟨g,w⟩
      have z := good.mem (H.atNode i)
      rw [H.filled,update_self] at z
      exact ⟨_,⟨v,r,k,good,rfl⟩,z⟩
    rintro ⟨q,m,h⟩
    obtain ⟨r,k,g,_⟩ := enter_splice m h
    exact ⟨r,⟨k,g.1⟩,g.2⟩
  intro v q r h j s k
  obtain ⟨l,il,gl,rfl⟩ := enter_splice h s
  obtain ⟨m,im,gm,rfl⟩ := enter_splice j k
  exact congrFun (u il im gl gm) _

def stateParts {B : Aut S R} [Finite R] (st : Statewise B) {L : Language S}
    {K : Set R} (g : StatePartition B K L) : Partition L where
  Index := ↥K
  cell q := stateLang B q
  good q := state_unamb st q
  cover t := (g.1 t).trans ⟨fun ⟨q,k,a⟩ => ⟨⟨q,k⟩,a⟩,fun ⟨q,a⟩ => ⟨_,q.property,a⟩⟩
  disjoint t q r a b := Subtype.ext (g.2 t _ _ q.property r.property a b)

omit [DecidableEq I] in
theorem trimmed_for (a : Admissible A D) (g : x ∈ Surface A H t D) :
    ∃ (R : Type) (_ : Finite R) (B : Aut S R), Statewise B ∧ Lang B = fiber A D := by
  obtain ⟨Q',f,A',u,e⟩ := a.2
  obtain ⟨b,_,h⟩ := g
  obtain ⟨i,z,s⟩ := trimming u ⟨_,by rw [e];exact h⟩
  exact ⟨_,inferInstance,trim A' i,s,z.trans e⟩

theorem onehole (a : Admissible A D) (g : x ∈ Surface A H t D) (i : I) :
    Admissible A (SectionAt (Surface A H t D) x i) ∧
    ∀ (R : Type) [Finite R] (B : Aut S R), Statewise B → Lang B = fiber A D →
      (range (fun b : {b : I → Tree S // ∀ j, prof A (b j) = x j} =>
        enters B H t i b.val)).Finite ∧
      ∀ b : I → Tree S, (∀ j, prof A (b j) = x j) →
        StatePartition B (enters B H t i b) (fiber A (SectionAt (Surface A H t D) x i)) := by
  obtain ⟨R,fr,B,s,e⟩ := trimmed_for a g
  obtain ⟨b,eq,_⟩ := g
  refine ⟨⟨?_,(stateParts s (entering_partition (s B.start) e i b eq (H := H) (t := t))).good_all⟩,?_⟩
  · intro y h
    have m := surface_real (x := update x i y) (H := H) (t := t) (D := D) (A := A) h i
    rwa [update_self] at m
  intro R' _ B' s' e'
  exact ⟨Set.toFinite _,fun b' eq' => entering_partition (s' _) e' i b' eq'⟩

theorem one_step (a : Admissible A D) (g : x ∈ Surface A H t D)
    (edge : ∀ i, Adj A (SectionAt (Surface A H t D) x i) (x i) (y i)) :
    y ∈ Surface A H t D := by
  obtain ⟨R,fr,B,st,eq⟩ := trimmed_for a g
  let F := Surface A H t D
  have choose_pair (i : I) : ∃ u v, prof A u = x i ∧ prof A v = y i ∧
      ∀ b : I → Tree S, (∀ j, prof A (b j) = x j) →
      ∀ q ∈ enters B H t i b, q ∈ prof B u → q ∈ prof B v := by
    let L := fiber A (SectionAt F x i)
    let J := {K : Set R // StatePartition B K L}
    let parts := fun K : J => stateParts st K.property
    let p := Partition.common (onehole a g i).1.2 parts
    obtain ⟨c,u,v,b,d,hu,hv⟩ := (edge i).2.2 p
    refine ⟨u,v,hu,hv,fun l e q hq ok => ?_⟩
    let j : J := ⟨_,entering_partition (st B.start) eq i l e (H := H) (t := t)⟩
    have k := j.property.2 u q (c j).val hq (c j).property ok (b.2 j)
    rw [k];exact d.2 j
  choose u v hu hv transfer using choose_pair
  apply (surface_iff hv).mpr
  have init : Lang B (H.fill t u) := by rw [eq];exact (surface_iff hu).mp g
  obtain ⟨r,⟨ini,k⟩,z⟩ := init
  have run : Success B (H.fill t u) r := ⟨k,z⟩
  have next (i) : r (H.atNode i) ∈ prof B (v i) := by
    apply transfer i u hu
    · exact ⟨u i,r,ini,by rw [update_eq_self];exact run,rfl⟩
    simpa only [H.filled] using run.mem (H.atNode i)
  choose l e good using next
  have added := H.graft (t' := H.fill t v) run
    (fun _ o => (H.outside _ _ o).trans (H.outside _ _ o).symm) l e
    (fun i => by rw [H.filled]; exact good i)
  rw [← eq]
  exact ⟨_,⟨added.1.trans ini,added.2.1⟩,added.2.2⟩

end UPTA

