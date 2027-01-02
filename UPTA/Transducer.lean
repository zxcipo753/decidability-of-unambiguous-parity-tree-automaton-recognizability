module
public import UPTA.Languages

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


structure Transducer (R S I : Type) where
  start : I
  step : I → R → Bool → I
  out : I → R → S

namespace Transducer

variable (T : Transducer R S I) (B : Aut S Q)

def memory (b : Tree R) := descend T.start (fun v i => T.step i (b v))
def output (b : Tree R) : Tree S := fun v => T.out (T.memory b v) (b v)

def inverse : Aut R (I × Q) where
  start := (T.start,B.start)
  color p := B.color p.2
  edge p a l := (∀ d, (l d).1 = T.step p.1 a d) ∧ B.edge p.2 (T.out p.1 a) (Prod.snd ∘ l)

theorem restrictRun {b : Tree R} {r : Tree (I × Q)} (h : Run (T.inverse B) b r) :
    Prod.fst ∘ r = T.memory b ∧ Run B (T.output b) (Prod.snd ∘ r) := by
  have eq : Prod.fst ∘ r = T.memory b := by
    funext v
    induction v with
    | nil => exact congrArg Prod.fst h.1
    | cons d v ih => exact ((h.2 v).1 d).trans (congrArg (fun i => T.step i (b v) d) ih)
  refine ⟨eq,congrArg Prod.snd h.1,fun v => ?_⟩
  rw [output,← eq]; exact (h.2 v).2

theorem inv_lang (b : Tree R) : Lang (T.inverse B) b ↔ Lang B (T.output b) := by
  constructor
  · rintro ⟨r,h,w⟩
    exact ⟨_,(T.restrictRun B h).2,w⟩
  rintro ⟨r,h,w⟩
  exact ⟨fun v => (T.memory b v,r v),⟨Prod.ext rfl h.1,fun v => ⟨fun _ => rfl,h.2 v⟩⟩,w⟩

theorem inv_unamb (h : UAut B) : UAut (T.inverse B) := by
  intro b r s i j g f
  obtain ⟨er,ar⟩ := T.restrictRun B (b := b) (r := r) ⟨i,g.1⟩
  obtain ⟨es,as'⟩ := T.restrictRun B (b := b) (r := s) ⟨j,f.1⟩
  have l := h ar.1 as'.1 ⟨ar.2,g.2⟩ ⟨as'.2,f.2⟩
  exact funext fun v => Prod.ext (congrFun (er.trans es.symm) v) (congrFun l v)

end Transducer

abbrev ConeType (t : Tree S) := ↥(range (cone t))
def here (t : Tree S) (v : Addr) : ConeType t := ⟨_,v,rfl⟩
def below {t : Tree S} (p : ConeType t) (d : Bool) : ConeType t :=
  ⟨cone p.val [d],by obtain ⟨v,hv⟩ := p.property;rw [← hv,subcone];exact ⟨_,rfl⟩⟩

theorem here_step (t : Tree S) (v d) : below (here t v) d = here t (d::v) :=
  Subtype.ext (subcone t v [d])

theorem here_root (t : Tree S) (v) : (here t v).val [] = t v := rfl

abbrev Memory (g : Tree I) (rep : ConeType g → Tree S) :=
  ConeType g ⊕ (Σ i, ConeType (rep i))

def switch (g : Tree I) (a : I → S) (rep : ConeType g → Tree S) :
    Transducer Bool S (Memory g rep) where
  start := .inl (here g [])
  step m b d := match m with
    | .inl p => if b then .inr ⟨p,here (rep p) [d]⟩ else .inl (below p d)
    | .inr ⟨p,t⟩ => .inr ⟨p,below t d⟩
  out m b := match m with
    | .inl p => if b then rep p [] else a (p.val [])
    | .inr ⟨_,t⟩ => t.val []

theorem switch_finite {g : Tree I} (r : Regular g) {rep : ConeType g → Tree S}
    (s : ∀ i, Regular (rep i)) : Finite (Memory g rep) := by
  have : Finite (ConeType g) := r
  have : ∀ i, Finite (ConeType (rep i)) := s
  infer_instance

theorem substitution {g : Tree I} (a : I → S) (rep : ConeType g → Tree S)
    (b : Tree Bool) :
    ∃ live : Addr → Prop, live [] ∧
      (∀ v, live v → b v = false → (switch g a rep).output b v = a (g v) ∧
        ∀ d, live (d::v)) ∧
      ∀ v, live v → b v = true → cone ((switch g a rep).output b) v = rep (here g v) := by
  let T := switch g a rep
  let live := fun v => T.memory b v = .inl (here g v)
  refine ⟨live,rfl,?_,?_⟩
  · intro v hv e
    change T.memory b v = _ at hv
    constructor
    · change T.out (T.memory b v) _ = _
      rw [hv,e];rfl
    intro d
    change T.step (T.memory b v) _ d = _
    rw [hv,e,← here_step];rfl
  intro v hv e
  change T.memory b v = _ at hv
  let p := here g v
  have inside (u : Addr) (n : u ≠ []) :
      T.memory b (u ++ v) = .inr ⟨p,here (rep p) u⟩ := by
    induction u with
    | nil => contradiction
    | cons d u ih =>
      change T.step (T.memory b (u ++ v)) (b (u ++ v)) d = _
      by_cases z : u = []
      · subst u
        rw [List.nil_append,hv,e];rfl
      rw [ih z]
      exact congrArg (fun y => Sum.inr (Sigma.mk p y)) (here_step (rep p) u d)
  funext u
  change T.out (T.memory b (u ++ v)) (b (u ++ v)) = _
  by_cases n : u = []
  · subst u;rw [List.nil_append,hv,e];rfl
  rw [inside _ n];rfl

end UPTA

