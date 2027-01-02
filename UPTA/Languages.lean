module
public import UPTA.Monitor

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

abbrev Language (S : Type) := Set (Tree S)

def Recognized (L : Language S) := ∃ (Q : Type) (_ : Finite Q) (A : Aut S Q), Lang A = L

def Unamb (L : Language S) :=
  ∃ (Q : Type) (_ : Finite Q) (A : Aut S Q), UAut A ∧ Lang A = L

theorem Unamb.recognized {L : Language S} (h : Unamb L) : Recognized L := by
  obtain ⟨Q,f,A,_,e⟩ := h
  exact ⟨Q,f,A,e⟩

def parityReader [Fintype Q] [DecidableEq Q] (c : Q → ℕ) (n) (cap : ∀ q, c q < n) :
    Reader Q (fun w => Wins (c ∘ w)) where
  State := Fin (n+1)
  start := 0
  step _ a := ⟨c a,(cap a).trans (Nat.lt_succ_self _)⟩
  color := Fin.val
  bound := n+1
  cap q := q.isLt
  exactRun w u _ step := by
    apply wins_tail 1
    rintro (_|i) hi
    · omega
    simp only [comp_apply,step,Nat.add_sub_cancel]

def intersectPlan {h k} (A : Program Bool S Q h) (B : Program Bool S R k) :
    Plan S (Q × R) (Q × R) where
  start := (A.aut.start,B.aut.start)
  legal p a l := A.test p.1 a (Prod.fst ∘ l) && B.test p.2 a (Prod.snd ∘ l)
  emit p _ _ _ := p

def JointWin (A : Aut S Q) (B : Aut S R) (w : ℕ → Q × R) :=
  Wins ((A.color ∘ Prod.fst) ∘ w) ∧ Wins ((B.color ∘ Prod.snd) ∘ w)

def jointTest [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {h k}
    (A : Program Bool S Q h) (B : Program Bool S R k) : Reader (Q × R) (JointWin A.aut B.aut) :=
  (parityReader (A.aut.color ∘ Prod.fst) h (fun p => A.bound p.1)).both
    (parityReader (B.aut.color ∘ Prod.snd) k (fun p => B.bound p.2))

theorem joint_valid {h k} (A : Program Bool S Q h) (B : Program Bool S R k) (t : Tree S)
    (r : Tree (Q × R)) :
    (intersectPlan A B).Valid (JointWin A.aut B.aut) t r ↔
    (Run A.aut t (Prod.fst ∘ r) ∧ AllWin (A.aut.color ∘ Prod.fst ∘ r)) ∧
    (Run B.aut t (Prod.snd ∘ r) ∧ AllWin (B.aut.color ∘ Prod.snd ∘ r)) := by
  constructor
  · rintro ⟨i,g,p⟩
    simp only [intersectPlan,Bool.and_eq_true,A.correct,B.correct] at g
    refine ⟨⟨⟨congrArg Prod.fst i,fun v => (g v).1⟩,?_⟩,⟨congrArg Prod.snd i,fun v => (g v).2⟩,?_⟩
    · intro u b; obtain ⟨d,rfl⟩ := branch_dirs b; exact (p d).1
    intro u b; obtain ⟨d,rfl⟩ := branch_dirs b; exact (p d).2
  rintro ⟨⟨⟨i,g⟩,p⟩,⟨j,f⟩,q⟩
  refine ⟨Prod.ext i j,?_,fun d => ⟨p _ (nodes_branch d),q _ (nodes_branch d)⟩⟩
  intro v
  simp only [intersectPlan,Bool.and_eq_true,A.correct,B.correct]
  exact ⟨g v,f v⟩

def meetProgram [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {h k}
    (A : Program Bool S Q h) (B : Program Bool S R k) :=
  (intersectPlan A B).machine (jointTest A B)

theorem meet_iff [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {h k}
    (A : Program Bool S Q h) (B : Program Bool S R k) (t : Tree S) :
    Lang (meetProgram A B).aut t ↔ Lang A.aut t ∧ Lang B.aut t := by
  rw [meetProgram,Plan.language]
  simp only [joint_valid]
  constructor
  · rintro ⟨r,a,b⟩
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  rintro ⟨⟨u,a⟩,v,b⟩
  exact ⟨fun x => (u x,v x),a,b⟩

theorem meet_unique [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {h k}
    (A : Program Bool S Q h) (B : Program Bool S R k) (a : UAut A.aut) (b : UAut B.aut) :
    UAut (meetProgram A B).aut := by
  apply Plan.unique
  intro t r s x y
  rw [joint_valid] at x y
  have m := a x.1.1.1 y.1.1.1 ⟨x.1.1.2,x.1.2⟩ ⟨y.1.1.2,y.1.2⟩
  have n := b x.2.1.1 y.2.1.1 ⟨x.2.1.2,x.2.2⟩ ⟨y.2.1.2,y.2.2⟩
  exact funext fun v => Prod.ext (congrFun m v) (congrFun n v)

theorem asProgram [Finite Q] (A : Aut S Q) : ∃ n, ∃ B : Program Bool S Q n, B.aut = A := by
  classical
  obtain ⟨m,h⟩ := finite_ceiling A.color
  exact ⟨m+1,⟨A,fun q a l => decide (A.edge q a l),fun _ _ _ => decide_eq_true_iff ..,
    fun q => Nat.lt_succ_of_le (h q)⟩,rfl⟩

theorem Unamb.inter {L M : Language S} (l : Unamb L) (m : Unamb M) : Unamb (L ∩ M) := by
  classical
  obtain ⟨Q,f,A,a,rfl⟩ := l
  obtain ⟨R,g,B,b,rfl⟩ := m
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite R
  obtain ⟨_,U,rfl⟩ := asProgram A
  obtain ⟨_,V,rfl⟩ := asProgram B
  exact ⟨_,inferInstance,(meetProgram U V).aut,meet_unique U V a b,
    funext fun t => propext (meet_iff U V t)⟩

theorem Recognized.inter {L M : Language S} (l : Recognized L) (m : Recognized M) :
    Recognized (L ∩ M) := by
  classical
  obtain ⟨Q,f,A,rfl⟩ := l
  obtain ⟨R,g,B,rfl⟩ := m
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite R
  obtain ⟨_,U,rfl⟩ := asProgram A
  obtain ⟨_,V,rfl⟩ := asProgram B
  exact ⟨_,inferInstance,(meetProgram U V).aut,funext fun t => propext (meet_iff U V t)⟩

theorem Recognized.compl {L : Language S} (l : Recognized L) : Recognized Lᶜ := by
  classical
  obtain ⟨Q,f,A,rfl⟩ := l
  let := Fintype.ofFinite Q
  obtain ⟨_,U,rfl⟩ := asProgram A
  exact ⟨_,inferInstance,(dual U).aut,funext fun t => propext (dual_iff U t)⟩

def pull (A : Aut S Q) (f : I → S) : Aut I Q :=
  ⟨A.start,A.color,fun q a l => A.edge q (f a) l⟩

theorem Recognized.pullback {L : Language S} (l : Recognized L) (f : I → S) :
    Recognized {t : Tree I | f ∘ t ∈ L} := by
  obtain ⟨Q,fin,A,rfl⟩ := l
  exact ⟨Q,fin,pull A f,rfl⟩

theorem Recognized.witness {L : Language S} (l : Recognized L) (ne : L.Nonempty) :
    ∃ t ∈ L, Regular t := by
  obtain ⟨Q,f,A,rfl⟩ := l
  obtain ⟨t,r,h⟩ := regular_witness A ne
  exact ⟨t,h,r⟩

end UPTA

