module
public import UPTA.Certification

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

def firstPassing {X : Type*} (test : X → Bool) : List X → Option X
  | [] => none
  | x::l => if test x then some x else firstPassing test l

theorem firstPassing_some {X : Type*} {test : X → Bool} {l : List X} {x : X}
    (h : firstPassing test l = some x) : test x = true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [firstPassing] at h
    split at h
    · exact Option.some.inj h ▸ ‹test a = true›
    exact ih h

theorem firstPassing_none {X : Type*} {test : X → Bool} {l : List X}
    (h : firstPassing test l = none) : ∀ x ∈ l, test x ≠ true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [firstPassing] at h
    split at h
    · contradiction
    rintro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · assumption
    exact ih h x m

abbrev Design (S Q : Type) := Label Q × Table S Q

-- Enumerate the finite superset of all root labels and rectangle tables.
-- The two semantic checks also work on a table which is not a partition.
set_option synthInstance.maxSize 4096 in
def designs [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (s : Enumeration S) (e : Enumeration Q) : Enumeration (Design S Q) :=
  let l := e.bits.bits
  l.prod (l.prod (s.prod (l.prod l))).bits

variable [Fintype Q] [DecidableEq Q] {h : ℕ}
    (A : Program Bool S Q h) (e : Enumeration Q)

def buildDesign (x : Design S Q) :=
  (candidate x.1 x.2).machine (suffixTest A e)

theorem successful_design (u : Unamb (Lang A.aut)) :
    let x : Design S Q := (rootLabel A.aut,chosen A.aut)
    UAut (buildDesign A e x).aut ∧ Lang (buildDesign A e x).aut = Lang A.aut := by
  intro x
  constructor
  · apply Plan.unique
    rintro t r s ⟨i,a,b⟩ ⟨j,c,d⟩
    exact label_unique (A := A.aut) (t := t) (i.trans j.symm) ⟨a,b⟩ ⟨c,d⟩
  funext t
  apply propext
  rw [buildDesign,Plan.language]
  constructor
  · rintro ⟨r,i,a,b⟩
    have g := correct_root (A := A.aut) (t := t) (r := r) ⟨a,b⟩
    rw [i] at g
    exact (root_mem ..).mp g
  intro g
  obtain ⟨r,j,_⟩ := truelabel u g
  exact ⟨r,j⟩

variable [Fintype S] [DecidableEq S] (s : Enumeration S)

def certify (x : Design S Q) :=
  checkUnique (buildDesign A e x) && languageEqual (buildDesign A e x) A

omit [DecidableEq S] in
theorem certify_iff (x : Design S Q) :
    certify A e x = true ↔ UAut (buildDesign A e x).aut ∧
      Lang (buildDesign A e x).aut = Lang A.aut := by
  rw [certify,Bool.and_eq_true,check_unique_iff,equal_iff]

def search :=
  (firstPassing (certify A e) (designs s e).items).map (buildDesign A e)

theorem returns {U} (k : search A e s = some U) : UAut U.aut ∧ Lang U.aut = Lang A.aut := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp k
  exact (certify_iff A e x).mp (firstPassing_some hx)

theorem exhaustion (k : search A e s = none) : ¬Unamb (Lang A.aut) := by
  intro u
  have no := Option.map_eq_none_iff.mp k
  let x : Design S Q := (rootLabel A.aut,chosen A.aut)
  exact firstPassing_none no x ((designs s e).full x)
    ((certify_iff A e x).mpr (successful_design A e u))

theorem decision :
    ((search A e s).isSome = true ↔ Unamb (Lang A.aut)) ∧
    (∀ U, search A e s = some U → UAut U.aut ∧ Lang U.aut = Lang A.aut) := by
  refine ⟨?_,fun _ => returns A e s⟩
  cases k : search A e s with
  | none => exact iff_of_false (by intro he;contradiction) (exhaustion A e s k)
  | some U =>
    obtain ⟨u,g⟩ := returns A e s k
    exact iff_of_true rfl ⟨_,inferInstance,U.aut,u,g⟩

-- Direct input format. The output state type and priority ceiling are computed
-- from the input, without any supplied bound on the new presentation.
structure Input (m n : ℕ) where
  start : Fin n
  color : Fin n → ℕ
  row : Fin n → Fin m → Fin n → Fin n → Bool

def Input.program {m n} (B : Input m n) :
    Program Bool (Fin m) (Fin n) (Finset.univ.sup B.color + 1) where
  aut := ⟨B.start,B.color,fun q a l => B.row q a (l false) (l true) = true⟩
  test q a l := B.row q a (l false) (l true)
  correct _ _ _ := Iff.rfl
  bound q := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q))

def solve {m n} (B : Input m n) := search B.program (.fin n) (.fin m)

theorem recognizability {m n} (B : Input m n) :
    ((solve B).isSome = true ↔ Unamb (Lang B.program.aut)) ∧
    (∀ U, solve B = some U → UAut U.aut ∧ Lang U.aut = Lang B.program.aut) :=
  decision B.program _ _

end UPTA

