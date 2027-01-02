module
public import UPTA.Masks

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

def descend (x : Q) (step : Addr → Q → Bool → Q) : Tree Q
  | [] => x
  | d::v => step v (descend x step v) d

def children (r : Tree Q) (v : Addr) := fun d => r (d::v)

structure Plan (S Q I : Type) where
  start : Q
  legal : Q → S → (Bool → Q) → Bool
  emit : Q → S → (Bool → Q) → Bool → I

namespace Plan
variable {L : (ℕ → I) → Prop} (P : Plan S Q I) (M : Reader I L)

def word (t : Tree S) (r : Tree Q) (d : Bits) : ℕ → I :=
  fun i => P.emit (r (nodes d i)) (t (nodes d i)) (children r (nodes d i)) (d i)

def Valid (L : (ℕ → I) → Prop) (t : Tree S) (r : Tree Q) :=
  r [] = P.start ∧ (∀ v, P.legal (r v) (t v) (children r v) = true) ∧ ∀ d, L (P.word t r d)

def machine :
    Program Bool S (Q × M.State) M.bound where
  aut := ⟨(P.start,M.start),fun p => M.color p.2,fun p a l =>
    P.legal p.1 a (Prod.fst ∘ l) = true ∧
    ∀ d, (l d).2 = M.step p.2 (P.emit p.1 a (Prod.fst ∘ l) d)⟩
  test p a l := P.legal p.1 a (Prod.fst ∘ l) && decide
    (∀ d, (l d).2 = M.step p.2 (P.emit p.1 a (Prod.fst ∘ l) d))
  correct _ _ _ := by simp
  bound p := M.cap p.2

def memory (t : Tree S) (r : Tree Q) :=
  descend M.start (fun v x d => M.step x (P.emit (r v) (t v) (children r v) d))

theorem path_test (t : Tree S) (r : Tree Q) :
    AllWin (M.color ∘ P.memory M t r) ↔ ∀ d, L (P.word t r d) := by
  have eq (d) := M.exactRun (P.word t r d) (P.memory M t r ∘ nodes d) rfl (fun _ => rfl)
  constructor
  · exact fun h d => (eq d).mp (h _ (nodes_branch d))
  intro g u br
  obtain ⟨d,rfl⟩ := branch_dirs br
  exact (eq d).mpr (g _)

theorem runs (t : Tree S) (u : Tree (Q × M.State)) :
    (Run (P.machine M).aut t u ∧ AllWin ((P.machine M).aut.color ∘ u)) ↔
    P.Valid L t (Prod.fst ∘ u) ∧ Prod.snd ∘ u = P.memory M t (Prod.fst ∘ u) := by
  let r := Prod.fst ∘ u
  constructor
  · rintro ⟨⟨e,g⟩,h⟩
    have eq : Prod.snd ∘ u = P.memory M t r := by
      funext v
      induction v with
      | nil => exact congrArg Prod.snd e
      | cons d v ih =>
        exact ((g v).2 d).trans (congrArg
          (fun x => M.step x (P.emit (r v) (t v) (children r v) d)) ih)
    refine ⟨⟨congrArg Prod.fst e,fun v => (g v).1,(P.path_test M t r).mp ?_⟩,eq⟩
    rw [← eq];exact h
  rintro ⟨⟨e,l,w⟩,a⟩
  refine ⟨⟨Prod.ext e (congrFun a []),fun v => ⟨l _,fun d => ?_⟩⟩,?_⟩
  · exact (congrFun a (d::v)).trans (congrArg
      (fun x => M.step x (P.emit (r v) (t v) (children r v) d)) (congrFun a v).symm)
  change AllWin (M.color ∘ (Prod.snd ∘ u))
  rw [a]
  exact (P.path_test M t r).mpr w

theorem bijection (t : Tree S) (r : Tree Q) :
    (P.Valid L t r ↔ ∃ u, Run (P.machine M).aut t u ∧ AllWin ((P.machine M).aut.color ∘ u) ∧
      Prod.fst ∘ u = r) ∧
    (∀ u v, Run (P.machine M).aut t u → AllWin ((P.machine M).aut.color ∘ u) →
      Run (P.machine M).aut t v → AllWin ((P.machine M).aut.color ∘ v) →
      Prod.fst ∘ u = Prod.fst ∘ v → u = v) := by
  constructor
  · constructor
    · intro h
      let u := fun x => (r x,P.memory M t r x)
      have g := (P.runs M t u).mpr ⟨h,rfl⟩
      exact ⟨u,g.1,g.2,rfl⟩
    rintro ⟨u,a,b,rfl⟩
    exact ((P.runs M t u).mp ⟨a,b⟩).1
  intro u v i j k l e
  have a := ((P.runs M t u).mp ⟨i,j⟩).2
  have b := ((P.runs M t v).mp ⟨k,l⟩).2
  rw [e] at a
  exact funext fun x => Prod.ext (congrFun e x) (congrFun (a.trans b.symm) x)

theorem language (t : Tree S) :
    Lang (P.machine M).aut t ↔ ∃ r, P.Valid L t r := by
  constructor
  · rintro ⟨u,g,w⟩
    exact ⟨_,((P.runs M t u).mp ⟨g,w⟩).1⟩
  rintro ⟨r,h⟩
  obtain ⟨u,a,b,_⟩ := (P.bijection M t r).1.mp h
  exact ⟨u,a,b⟩

theorem unique (h : ∀ t r s, P.Valid L t r → P.Valid L t s → r = s) :
    UAut (P.machine M).aut := by
  intro t u v i j a b
  have g : Run (P.machine M).aut t u := ⟨i,a.1⟩
  have k : Run (P.machine M).aut t v := ⟨j,b.1⟩
  exact (P.bijection M t (Prod.fst ∘ u)).2 u v g a.2 k b.2
    (h _ _ _ ((P.runs M t u).mp ⟨g,a.2⟩).1 ((P.runs M t v).mp ⟨k,b.2⟩).1)

end Plan

abbrev Table (S Q : Type) := (Label Q × S × Label Q × Label Q) → Bool

def candidate (D : Label Q) (T : Table S Q) : Plan S (Label Q) (Bar S Q) where
  start := D
  legal x a l := T (x,a,l false,l true)
  emit x a l d := (x,a,d,l (!d))

abbrev Successful (A : Aut S Q) (D : Label Q) (T : Table S Q) :=
  (candidate D T).Valid (Suffix A)

variable [Fintype Q] [DecidableEq Q] {h : ℕ}

def construct (A : Program Bool S Q h) (e : Enumeration Q) (D : Label Q) (T : Table S Q) :=
  (candidate D T).machine (suffixTest A e)

theorem monitor (A : Program Bool S Q h) (e : Enumeration Q) (D : Label Q) (T : Table S Q)
    (t : Tree S) (r : Tree (Label Q)) :
    (Successful A.aut D T t r ↔ ∃ u, Run (construct A e D T).aut t u ∧
      AllWin ((construct A e D T).aut.color ∘ u) ∧ Prod.fst ∘ u = r) ∧
    (∀ u v, Run (construct A e D T).aut t u → AllWin ((construct A e D T).aut.color ∘ u) →
      Run (construct A e D T).aut t v → AllWin ((construct A e D T).aut.color ∘ v) →
      Prod.fst ∘ u = Prod.fst ∘ v → u = v) :=
  (candidate _ T).bijection (suffixTest A e) t r

end UPTA

