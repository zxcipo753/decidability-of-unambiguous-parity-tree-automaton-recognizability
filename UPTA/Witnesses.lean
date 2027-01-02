module
public import UPTA.Generators

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective Generator

def tuples {X : Type*} (l : List X) : (n : ℕ) → List (Fin n → X)
  | 0 => [Fin.elim0]
  | n+1 => l.flatMap fun x => (tuples l n).map (fun y => Fin.cases x y)

theorem tuples_iff {X : Type*} (l : List X) (n) (w : Fin n → X) :
    w ∈ tuples l n ↔ ∀ i, w i ∈ l := by
  induction n with
  | zero => simp [tuples,show w = Fin.elim0 by funext i;exact Fin.elim0 i]
  | succ n ih =>
    rw [tuples,List.mem_flatMap]
    constructor
    · rintro ⟨x,h,k⟩
      obtain ⟨y,t,rfl⟩ := List.mem_map.mp k
      intro i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact (ih _).mp t j
    intro h
    refine ⟨w 0,h 0,List.mem_map.mpr ⟨fun i => w i.succ,(ih _).mpr (fun i => h _),?_⟩⟩
    funext i;cases i using Fin.cases <;> rfl

def twoGens (x y : Generator Bool) (d : Bool) := if d then y else x

abbrev Gens := List (Generator Bool)

def tokens (l : Gens) : List Token := l.flatMap (fun x => [(false,x),(true,x)])

theorem token_iff {l : Gens} {z : Token} : z ∈ tokens l ↔ z.2 ∈ l := by
  rcases z with ⟨(_|_),g⟩ <;> simp [tokens]

def expand (k : ℕ) (l : Gens) : Gens :=
  l ++ l.flatMap (fun x => l.map (fun y => binary (twoGens x y))) ++
    (List.range k).flatMap fun n => (tuples (tokens l) (n+1)).map (circular n)

theorem expanded (k) (l : Gens) (z) : z ∈ expand k l ↔
    (z ∈ l ∨ ∃ x ∈ l, ∃ y ∈ l, binary (twoGens x y) = z) ∨
    ∃ n < k, ∃ w : Fin (n+1) → Token, (∀ i, (w i).2 ∈ l) ∧ circular n w = z := by
  simp only [expand,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,tuples_iff,token_iff]

def layers (k : ℕ) : ℕ → Gens
  | 0 => [uniform true]
  | n+1 => expand k (layers k n)

theorem layers_rank (k n) (g) (h : g ∈ layers k n) : RankLE g.tree n := by
  induction n generalizing g with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact marked_good.2
  | succ n ih =>
    rcases (expanded k (layers k n) g).mp h with (b|⟨x,u,y,v,rfl⟩)|⟨m,_,w,j,rfl⟩
    · exact rank_mono (ih _ b) (Nat.le_succ _)
    · rw [binary_tree]
      apply rank_mono _ (Nat.le_succ n)
      apply rank_fork
      rintro (_|_)
      · exact ih _ u
      exact ih _ v
    rw [circular_tree]
    exact rank_ray _ _ (fun _ => ih _ (j _))

def Found (A : Aut Bool Q) (n : ℕ) : Symbols Q :=
  {p | ∃ b, ∀ k ≥ b, ∃ g ∈ layers k n, prof A g.tree = p}

theorem found_inc (A : Aut Bool Q) (n) : Found A n ⊆ Found A (n+1) := by
  rintro p ⟨b,h⟩
  refine ⟨b,fun k hk => ?_⟩
  obtain ⟨g,m,e⟩ := h k hk
  exact ⟨g,(expanded _ _ _).mpr (Or.inl (Or.inl m)),e⟩

theorem found_ne (A : Aut Bool Q) (n) : prof A marked ∈ Found A n := by
  induction n with
  | zero => exact ⟨0,fun _ _ => ⟨uniform true,List.mem_singleton.mpr rfl,rfl⟩⟩
  | succ _ ih => exact found_inc _ _ ih

theorem word_mod {X : Type} {w : ℕ → X} {n : ℕ} (per : ∀ i, w (i+n) = w i)
    (pos : 0 < n) (i) : w (i % n) = w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases a : i < n
    · rw [Nat.mod_eq_of_lt a]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
    rw [Nat.add_comm,Nat.add_mod_right,per]
    exact ih j (by omega)

theorem found_closed (A : Aut Bool Q) (n) (full : Found A (n+1) ⊆ Found A n) :
    Closed (parent A false) (periodicValue A) (Found A n) := by
  constructor
  · rintro p ⟨b,h⟩ q ⟨c,j⟩
    apply full
    refine ⟨max b c,fun k le => ?_⟩
    obtain ⟨x,m,rfl⟩ := h k ((le_max_left ..).trans le)
    obtain ⟨y,t,rfl⟩ := j k ((le_max_right ..).trans le)
    refine ⟨_,(expanded _ _ _).mpr (Or.inl (Or.inr ⟨x,m,y,t,rfl⟩)),?_⟩
    rw [binary_tree,← parent_eq,fork_root,fork_cone,fork_cone];rfl
  rintro w ⟨(_|m),pos,per⟩ side
  · omega
  apply full
  choose b h using fun i : Fin (m+1) => side i.val
  refine ⟨max (m+1) (Finset.univ.sup b),fun k le => ?_⟩
  choose g mem eq using fun i => h i k ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right ..).trans le))
  let l : Fin (m+1) → Token := fun i => ((w i.val).1,g i)
  refine ⟨_,(expanded _ _ _).mpr (Or.inr ⟨m,(le_max_left ..).trans le,l,mem,rfl⟩),?_⟩
  rw [circular_tree]
  have d : (fun i => (l (residue m i)).1) = Prod.fst ∘ w :=
    funext fun i => congrArg Prod.fst (word_mod per pos i)
  rw [d]
  exact (periodic_eq A _ _ (fun i => (eq _).trans (congrArg Prod.snd (word_mod per pos i)))).symm

theorem found_witness [Finite Q] (A : Aut Bool Q) (u : Statewise A) :
    ∃ p ∈ Found A (2^Nat.card Q-1), p ⊆ prof A zeroTree := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨n,le,h⟩ := count_limit (Found A) ⟨_,found_ne A 0⟩ (found_inc A)
  obtain ⟨P,sub,m⟩ := minimal_set (found_closed A n h) ⟨_,found_ne A n⟩
  have inc := inclusion A u m (by
    intro p hp
    obtain ⟨b,e⟩ := sub hp
    obtain ⟨g,_,k⟩ := e b le_rfl
    exact ⟨_,k⟩)
  obtain ⟨p,hp⟩ := m.1
  have aux (j) (lt : n ≤ j) : p ∈ Found A j := by
    induction lt with
    | refl => exact sub hp
    | step _ ih => exact found_inc _ _ ih
  exact ⟨p,aux _ (by simpa [Nat.card_eq_fintype_card] using le),inc _ hp⟩

def locateGenerator (n) (test : Generator Bool → Bool)
    (h : ∃ k, (firstPassing test (layers k n)).isSome = true) : Generator Bool :=
  (firstPassing test (layers (Nat.find h) n)).get (Nat.find_spec h)

theorem locate_spec (n) (test : Generator Bool → Bool)
    (h : ∃ k, (firstPassing test (layers k n)).isSome = true) :
    let g := locateGenerator n test h
    Regular g.tree ∧ Thin g.tree ∧ RankLE g.tree n ∧ test g = true := by
  intro g
  have pass : firstPassing test (layers (Nat.find h) n) = some g := (Option.some_get _).symm
  have inside (l : Gens) (p : firstPassing test l = some g) : g ∈ l := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      rw [firstPassing] at p
      split at p
      · exact List.mem_cons.mpr (Or.inl (Option.some.inj p).symm)
      exact List.mem_cons.mpr (Or.inr (ih p))
  have rank := layers_rank _ _ _ (inside _ pass)
  exact ⟨g.regular,thin_of_rank rank,rank,firstPassing_some pass⟩

variable [Fintype Q] [DecidableEq Q] {h} (A : Program Bool Bool Q h)

def erased (g : Generator Bool) :=
  decide (∀ q, g.test A q = true → (uniform false).test A q = true)

theorem erased_iff (g : Generator Bool) :
    erased A g = true ↔ prof A.aut g.tree ⊆ prof A.aut zeroTree := by
  simp only [erased,decide_eq_true_eq,test_iff]
  exact ⟨fun p _ => p _,fun p _ => @p _⟩

theorem termination (u : Statewise A.aut) :
    ∃ k, (firstPassing (erased A) (layers k (2^Fintype.card Q-1))).isSome = true := by
  obtain ⟨p,hp,h⟩ := found_witness A.aut u
  rw [Nat.card_eq_fintype_card] at hp
  obtain ⟨k,hk⟩ := hp
  obtain ⟨g,m,rfl⟩ := hk k le_rfl
  refine ⟨k,?_⟩
  cases e : firstPassing (erased A) (layers k (2^Fintype.card Q-1)) with
  | none => exact (firstPassing_none e g m ((erased_iff A g).mpr h)).elim
  | some => rfl

def erase (u : Statewise A.aut) := locateGenerator _ _ (termination A u)

theorem erasure (u : Statewise A.aut) :
    let t := (erase A u).tree
    Regular t ∧ Thin t ∧ RankLE t (2^Fintype.card Q-1) ∧ prof A.aut t ⊆ prof A.aut zeroTree := by
  obtain ⟨r,c,b,p⟩ := locate_spec _ _ (termination A u)
  exact ⟨r,c,b,(erased_iff A _).mp p⟩

theorem trimmed_statewise {B : Aut S R} (un : UAut B) (all : ∀ q, Retained B q) :
    Statewise B := by
  intro q t r s i j a b
  exact (insert_success (all q) i a).2 un i j a b

def eraseTrimmed (u : UAut A.aut) (all : ∀ q, Retained A.aut q) :=
  erase A (trimmed_statewise u all)

theorem trimmed_erasure (u : UAut A.aut) (all : ∀ q, Retained A.aut q) :
    let t := (eraseTrimmed A u all).tree
    Regular t ∧ Thin t ∧ RankLE t (2^Fintype.card Q-1) ∧ prof A.aut t ⊆ prof A.aut zeroTree :=
  erasure A (trimmed_statewise u all)

end UPTA

