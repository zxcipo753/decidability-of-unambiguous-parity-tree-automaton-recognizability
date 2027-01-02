module
public import UPTA.Substitute

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open scoped Classical

def twoHoles : Cut Bool where
  atNode d := [d]
  disjoint := by
    intro i j v w e
    have h := congrArg List.reverse e
    simpa using (List.cons.inj (show i::v.reverse = j::w.reverse by simpa using h)).1

abbrev pairs (A : Aut S Q) (D : Symbols Q) (a : S) :=
  Surface A twoHoles (fun _ => a) D

theorem two_fill (a : S) (b : Bool → Tree S) :
    twoHoles.fill (fun _ => a) b = fork a b := by
  apply twoHoles.ext
  · intro v h
    induction v using List.reverseRecOn with
    | nil => exact twoHoles.outside _ _ h
    | append_singleton u i _ => exact (h ⟨i,u,rfl⟩).elim
  intro i
  rw [Cut.filled]
  exact (fork_cone a b i).symm

theorem pair_iff {A : Aut S Q} {D : Symbols Q} {a : S} {x : VectorOf Bool Q} :
    x ∈ pairs A D a ↔ (∀ d, x d ∈ Real A) ∧ parent A a (x false) (x true) ∈ D := by
  have prod (b : Bool → Tree S) (e : ∀ i, prof A (b i) = x i) :
      prof A (twoHoles.fill (fun _ => a) b) = parent A a (x false) (x true) := by
    rw [two_fill,← parent_eq]
    simp only [fork_root,fork_cone,e]
  constructor
  · rintro ⟨b,e,h⟩
    exact ⟨fun d => ⟨_,e d⟩,by rw [← prod b e]; exact h⟩
  rintro ⟨r,h⟩
  choose b e using r
  exact ⟨b,e,show prof A _ ∈ D by rw [prod b e]; exact h⟩

def Authorized (A : Aut S Q) (D : Label Q) (a : S) (l : Bool → Label Q) :=
  Admissible A (accepts D) ∧ ∃ x ∈ pairs A (accepts D) a,
    ∀ d, accepts (l d) = Box A (pairs A (accepts D) a) x d

noncomputable def chosen (A : Aut S Q) : Table S Q :=
  fun z => decide (Authorized A z.1 z.2.1 (pair z.2.2.1 z.2.2.2))

def Legal (T : Table S Q) (D : Label Q) (a : S) (l : Bool → Label Q) :=
  T (D,a,l false,l true) = true

variable {A : Aut S Q} {D : Label Q} {a : S} {l l' : Bool → Label Q}

theorem chosen_iff : Legal (chosen A) D a l ↔ Authorized A D a l := by
  have eq : pair (l false) (l true) = l := by funext d;cases d <;> rfl
  simp only [Legal,chosen,decide_eq_true_eq,eq]

variable [Finite Q]

theorem factors (e : Legal (chosen A) D a l) (d) : Atom A (accepts (l d)) := by
  obtain ⟨ad,x,h,p⟩ := chosen_iff.mp e
  rw [p]
  exact (components (onehole ad h d).1 (section_mem h d)).1

theorem rectangle (e : Legal (chosen A) D a l) {x : VectorOf Bool Q}
    (b : ∀ d, x d ∈ accepts (l d)) : parent A a (x false) (x true) ∈ accepts D := by
  obtain ⟨ad,y,h,p⟩ := chosen_iff.mp e
  exact (pair_iff.mp (substitute ad h (y := x) (fun d => by rw [← p]; exact b d)).1).2

theorem rectangle_unique (e : Legal (chosen A) D a l) (f : Legal (chosen A) D a l')
    {x : VectorOf Bool Q} (b : ∀ d, x d ∈ accepts (l d)) (c : ∀ d, x d ∈ accepts (l' d)) :
    l = l' := by
  obtain ⟨ad,y,h,p⟩ := chosen_iff.mp e
  obtain ⟨_,z,g,q⟩ := chosen_iff.mp f
  have eq := (box_partition ad h g).mpr ⟨x,fun d => by rw [← p];exact b d,
    fun d => by rw [← q];exact c d⟩
  exact funext fun d => accepts_inj ((p d).trans ((congrFun eq d).trans (q d).symm))

omit [Finite Q] in
theorem rectangle_exists (ad : Admissible A (accepts D)) {x : VectorOf Bool Q}
    (r : ∀ d, x d ∈ Real A) (h : parent A a (x false) (x true) ∈ accepts D) :
    ∃ l, Legal (chosen A) D a l ∧ ∀ d, x d ∈ accepts (l d) := by
  let b := Box A (pairs A (accepts D) a) x
  exact ⟨fun d => codeSet (b d),chosen_iff.mpr ⟨ad,x,pair_iff.mpr ⟨r,h⟩,fun d =>
    accepts_codeSet (b d)⟩,fun d => by rw [accepts_codeSet]; exact own ..⟩

-- The root test is restricted to the realized alphabet.
noncomputable def rootLabel (A : Aut S Q) : Label Q :=
  codeSet {p | p ∈ Real A ∧ A.start ∈ p}

omit [Finite Q] in
theorem root_mem (A : Aut S Q) (t : Tree S) :
    prof A t ∈ accepts (rootLabel A) ↔ Lang A t := by
  rw [rootLabel,accepts_codeSet,lang_iff]
  exact ⟨fun a => a.2,fun h => ⟨⟨t,rfl⟩,h⟩⟩

omit [Finite Q] in
theorem root_good (a : Unamb (Lang A)) : Admissible A (accepts (rootLabel A)) := by
  refine ⟨by rw [rootLabel,accepts_codeSet];exact fun _ h => h.1,?_⟩
  have eq : fiber A (accepts (rootLabel A)) = Lang A := Set.ext (root_mem A)
  rw [eq]; exact a

end UPTA

