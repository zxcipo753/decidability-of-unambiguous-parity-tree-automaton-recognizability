module
public import UPTA.Languages

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Union
variable {F : I → Type} (A : ∀ i, Aut S (F i))

abbrev Tagged (F : I → Type) := Option (Sigma F)
def tag (i : I) (q : F i) : Tagged F := some ⟨i,q⟩

theorem tag_injective (i : I) : Injective (tag (F := F) i) := by
  intro x y e
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2

def merge : Aut S (Tagged F) where
  start := none
  color q := match q with
    | none => 0
    | some ⟨i,x⟩ => (A i).color x
  edge q a l := match q with
    | none => ∃ i b, (A i).edge (A i).start a b ∧ l = tag i ∘ b
    | some ⟨i,x⟩ => ∃ b, (A i).edge x a b ∧ l = tag i ∘ b

def pack (i : I) (r : Tree (F i)) : Tree (Tagged F)
  | [] => none
  | d::v => tag i (r (d::v))

theorem parity (i : I) (r : Tree (F i)) :
    AllWin ((merge A).color ∘ pack i r) ↔ AllWin ((A i).color ∘ r) := by
  apply forall_congr'
  intro u
  apply forall_congr'
  intro h
  apply wins_congr 1
  rintro (_|j) hj
  · omega
  obtain ⟨b,e⟩ := h.2 j
  simp only [comp_apply,e]
  rfl

theorem lift {t : Tree S} {i} {r : Tree (F i)} (g : Run (A i) t r)
    (h : AllWin ((A i).color ∘ r)) :
    Run (merge A) t (pack i r) ∧ AllWin ((merge A).color ∘ pack i r) := by
  refine ⟨⟨rfl,?_⟩,(parity ..).mpr h⟩
  rintro (_|⟨d,v⟩)
  · exact ⟨i,_,g.1 ▸ g.2 [],rfl⟩
  exact ⟨_,g.2 _,rfl⟩

theorem extract {t : Tree S} {u : Tree (Tagged F)} (g : Run (merge A) t u)
    (h : AllWin ((merge A).color ∘ u)) :
    ∃ i r, Run (A i) t r ∧ AllWin ((A i).color ∘ r) ∧ u = pack i r := by
  have k := g.2 []
  rw [g.1] at k
  obtain ⟨i,b,row,first⟩ := k
  have tagAt (v) : v ≠ [] → ∃ q : F i, u v = tag i q := by
    induction v with
    | nil => exact fun p => (p rfl).elim
    | cons d v ih =>
      intro _
      by_cases e : v = []
      · subst v; exact ⟨_,congrFun first d⟩
      obtain ⟨q,hq⟩ := ih e
      have r := g.2 v
      rw [hq] at r
      obtain ⟨l,_,e⟩ := r
      exact ⟨_,congrFun e d⟩
  have ux (v) : ∃ q : F i, (v = [] → q = (A i).start) ∧ (v ≠ [] → u v = tag i q) := by
    by_cases e : v = []
    · exact ⟨_,fun _ => rfl,fun n => (n e).elim⟩
    obtain ⟨q,a⟩ := tagAt v e
    exact ⟨q,fun k => (e k).elim,fun _ => a⟩
  choose r ini eq using ux
  have ep : u = pack i r := funext fun v => by
    cases v with
    | nil => exact g.1
    | cons d v => exact eq _ (by simp)
  refine ⟨i,r,⟨ini _ rfl,?_⟩,(parity ..).mp (ep ▸ h),ep⟩
  intro v
  have e : ∃ l, (A i).edge (r v) (t v) l ∧ children u v = tag i ∘ l := by
    by_cases z : v = []
    · subst v; rw [ini _ rfl];exact ⟨_,row,first⟩
    have p := g.2 v
    rw [eq v z] at p
    exact p
  obtain ⟨l,el,f⟩ := e
  have ch : (fun d => r (d::v)) = l := funext fun d =>
    tag_injective i ((eq (d::v) (by simp)).symm.trans (congrFun f d))
  rw [ch];exact el

theorem language (t : Tree S) : Lang (merge A) t ↔ ∃ i, Lang (A i) t := by
  constructor
  · rintro ⟨u,g,h⟩
    obtain ⟨i,r,a,b,_⟩ := extract A g h
    exact ⟨i,r,a,b⟩
  rintro ⟨i,r,g,h⟩
  exact ⟨_,lift A g h⟩

theorem unamb (un : ∀ i, UAut (A i)) (dis : ∀ t i j, Lang (A i) t → Lang (A j) t → i = j) :
    UAut (merge A) := by
  intro t r s e f a b
  obtain ⟨i,u,g,h,rfl⟩ := extract A ⟨e,a.1⟩ a.2
  obtain ⟨j,v,k,l,rfl⟩ := extract A ⟨f,b.1⟩ b.2
  have eq := dis t i j ⟨u,g,h⟩ ⟨v,k,l⟩
  subst j
  exact congrArg (pack i) (un i g.1 k.1 ⟨g.2,h⟩ ⟨k.2,l⟩)

end Union

theorem unamb_union [Finite I] (L : I → Language S) (u : ∀ i, Unamb (L i))
    (d : ∀ t i j, t ∈ L i → t ∈ L j → i = j) : Unamb {t | ∃ i, t ∈ L i} := by
  classical
  choose Q f A a e using u
  have dis (t) i j (h : Lang (A i) t) (g : Lang (A j) t) : i = j :=
    d t i j (by rw [← e];exact h) (by rw [← e]; exact g)
  exact ⟨_,inferInstance,Union.merge A,Union.unamb A a dis,funext fun t => propext
    ((Union.language A t).trans (exists_congr fun i => by rw [e];rfl))⟩

theorem unamb_empty : Unamb (∅ : Language S) := by
  simpa using unamb_union (I := Empty) (fun _ => (∅ : Language S))
    (fun i => nomatch i) (fun _ i => nomatch i)

theorem recognized_union [Finite I] (L : I → Language S) (u : ∀ i, Recognized (L i)) :
    Recognized {t | ∃ i, t ∈ L i} := by
  classical
  choose Q f A e using u
  exact ⟨_,inferInstance,Union.merge A,funext fun t => propext
    ((Union.language A t).trans (exists_congr fun i => by rw [e];rfl))⟩

end UPTA

