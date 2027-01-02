module
public import UPTA.Transducer
public import UPTA.Labelling
public import UPTA.ThinInduction

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


variable {A : Aut S Q} {t : Tree S} {r : Labelling Q}

theorem ray_good (c : Consistent A t r) (d : Bits) (u : Tree S)
    (same : ∀ i, u (nodes d i) = t (nodes d i))
    (good : ∀ i, prof A (cone u (side d i)) ∈ accepts (r (side d i))) :
    prof A u ∈ accepts (r []) := by
  have eq : prof A u = along A (readWord t r d) (fun i => prof A (cone u (side d i))) := by
    ext q
    rw [track_iff A u d]
    simp only [along,mem_ofPred_eq,readWord,comp_def,same]
  rw [eq]
  exact c.safe d _ good

theorem substituted_good [Finite Q] (c : Consistent A t r)
    {b : Tree Bool} (thin : Thin b) {u : Tree S} (live : Addr → Prop) (start : live [])
    (z : ∀ v, live v → b v = false → u v = t v ∧ ∀ d, live (d::v))
    (o : ∀ v, live v → b v = true → prof A (cone u v) ∈ accepts (r v)) :
    prof A u ∈ accepts (r []) := by
  let P := fun v => live v → prof A (cone u v) ∈ accepts (r v)
  have res : P [] := by
    apply thin_induction thin
    · exact fun v e a => o v a e
    · intro v zero h a
      exact row_above c.1 (z v a zero).1 (fun d => h d ((z v a zero).2 d))
    intro v d zero h a
    have active (i) : live (nodes d i ++ v) := by
      induction i with
      | zero => exact a
      | succ i ih => exact (z _ ih (zero i)).2 _
    apply ray_good (c.below v) d (cone u v) (fun i => (z _ (active i) (zero i)).1)
    intro i
    rw [subcone];exact h i ((z _ (active i) (zero i)).2 _)
  simpa only [cone_root] using res start

theorem regular_correct [Finite Q] {g : Tree (S × Label Q)} (reg : Regular g)
    (c : Consistent A (Prod.fst ∘ g) (Prod.snd ∘ g)) :
    prof A (Prod.fst ∘ g) ∈ accepts (g []).2 := by
  classical
  let t := Prod.fst ∘ g
  let r := Prod.snd ∘ g
  have atNode (v) : Admissible A (accepts (r v)) ∧ (accepts (r v)).Nonempty := by
    obtain ⟨ad,x,m,_⟩ := chosen_iff.mp (c.1 v)
    exact ⟨ad,_,(pair_iff.mp m).2⟩
  have witness (p : ConeType g) : ∃ u : Tree S, Regular u ∧
      prof A u ∈ accepts (p.val []).2 := by
    obtain ⟨v,e⟩ := p.property
    obtain ⟨ad,x,h⟩ := atNode v
    obtain ⟨w,hw⟩ := ad.1 h
    obtain ⟨u,hu,reg⟩ := ad.2.recognized.witness ⟨w,show prof A w ∈ _ by rw [hw];exact h⟩
    rw [← e,cone_nil]
    exact ⟨u,reg,hu⟩
  choose rep good mem using witness
  let T := switch g Prod.fst rep
  have fin := switch_finite reg good
  obtain ⟨R,fr,B,un,eq⟩ := (atNode []).1.2
  have accept (b : Tree Bool) (thin : Thin b) : Lang (T.inverse B) b := by
    rw [Transducer.inv_lang,eq]
    obtain ⟨live,start,z,o⟩ := substitution Prod.fst rep b
    apply substituted_good c thin live start z
    intro v a h
    rw [o v a h]
    exact mem (here g v)
  have all := no_separator _ (T.inv_unamb _ un) accept
  have e : T.output zeroTree = t := by
    obtain ⟨live,start,z,_⟩ := substitution Prod.fst rep zeroTree
    have every (v) : live v := by
      induction v with
      | nil => exact start
      | cons d v ih => exact (z v ih rfl).2 d
    exact funext fun v => (z v (every v) rfl).1
  rw [Transducer.inv_lang,e,eq] at all
  exact all

noncomputable def annotated [Fintype Q] [DecidableEq Q] (A : Aut S Q) (D : Label Q) :
    Plan (S × Label Q) (Label Q) (Bar S Q) where
  start := D
  legal x a l := decide (x = a.2) && chosen A (x,a.1,l false,l true)
  emit x a l d := (x,a.1,d,l (!d))

def annotatedLang (A : Aut S Q) (D : Label Q) : Language (S × Label Q) :=
  {g | (g []).2 = D ∧ Consistent A (Prod.fst ∘ g) (Prod.snd ∘ g)}

theorem annotation_regular [Finite Q] (A : Aut S Q) (D : Label Q) :
    Recognized (annotatedLang A D) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨n,U,rfl⟩ := asProgram A
  let e : Enumeration Q := ⟨Finset.univ.toList,by simp⟩
  let P := annotated U.aut D
  let M := suffixTest U e
  refine ⟨_,inferInstance,(P.machine M).aut,funext fun g => propext ?_⟩
  rw [Plan.language]
  constructor
  · rintro ⟨s,i,h,w⟩
    have same : s = Prod.snd ∘ g := funext fun v => of_decide_eq_true (Bool.and_eq_true_iff.mp (h v)).1
    subst s
    exact ⟨i,(fun v => (Bool.and_eq_true_iff.mp (h v)).2),w⟩
  rintro ⟨i,h,w⟩
  exact ⟨Prod.snd ∘ g,i,fun v => Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,h v⟩,w⟩

theorem correct_root [Finite Q] (c : Consistent A t r) :
    prof A t ∈ accepts (r []) := by
  have a := (chosen_iff.mp (c.1 [])).1
  have good := (annotation_regular A (r [])).inter (a.2.recognized.compl.pullback
    (@Prod.fst S (Label Q)))
  by_contra bad
  obtain ⟨g,⟨⟨ini,h⟩,n⟩,z⟩ := good.witness ⟨fun v => (t v,r v),⟨rfl,c⟩,bad⟩
  have k := regular_correct z h
  rw [ini] at k
  exact n k

theorem correct [Finite Q] (c : Consistent A t r) : Truth A t r :=
  fun v => correct_root (c.below v)

theorem label_unique [Finite Q] {s : Labelling Q} (e : r [] = s [])
    (c : Consistent A t r) (b : Consistent A t s) : r = s := by
  funext v
  induction v with
  | nil => exact e
  | cons d v ih =>
    have a := c.1 v
    rw [ih] at a
    exact congrFun (rectangle_unique a (b.1 v) (x := fun j => prof A (cone t (j::v)))
      (fun j => correct c _) (fun j => correct b _)) d

end UPTA

