module
public import UPTA.Suffix

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

structure Enumeration (X : Type) where
  items : List X
  full : ∀ x, x ∈ items

def allBits [DecidableEq Q] : List Q → List (Q → Bool)
  | [] => [fun _ => false]
  | q::l => (allBits l).flatMap fun f => [update f q false, update f q true]

theorem allBits_complete [DecidableEq Q] (l : List Q) (f : Q → Bool) :
    ∃ g ∈ allBits l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [allBits],by simp⟩
  | cons q l ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨update g q (f q),List.mem_flatMap.mpr ⟨g,hg,by cases f q <;> simp⟩,?_⟩
    intro i hi
    by_cases h : i = q
    · subst i; simp
    rw [update_of_ne h]
    exact e i ((List.mem_cons.mp hi).resolve_left h)

def Enumeration.bits [DecidableEq Q] (e : Enumeration Q) : Enumeration (Q → Bool) :=
  ⟨allBits e.items,fun f => by
    obtain ⟨g,h,t⟩ := allBits_complete e.items f
    exact (show g = f from funext fun i => t i (e.full i)) ▸ h⟩

def Enumeration.prod (x : Enumeration S) (y : Enumeration Q) : Enumeration (S × Q) :=
  ⟨x.items.flatMap (fun i => y.items.map (fun j => (i,j))),fun z =>
    List.mem_flatMap.mpr ⟨_,x.full z.1,List.mem_map.mpr ⟨_,y.full z.2,rfl⟩⟩⟩

def Enumeration.fin (n) : Enumeration (Fin n) := ⟨List.finRange n,by simp⟩

abbrev Mask (Q : Type) := Q → Bool
abbrev Label (Q : Type) := Mask Q → Bool

def decode (x : Mask Q) : Set Q := {q | x q = true}
def accepts (D : Label Q) : Set (Set Q) := {p | ∃ x, decode x = p ∧ D x = true}

open Classical in
noncomputable def encode (p : Set Q) : Mask Q := fun q => decide (q ∈ p)

open Classical in
noncomputable def codeSet (D : Set (Set Q)) : Label Q := fun x => decide (decode x ∈ D)

@[simp] theorem decode_encode (p : Set Q) : decode (encode p) = p := by
  classical
  ext q; simp [decode,encode]

theorem decode_inj : Injective (decode (Q := Q)) := by
  intro x y e
  exact funext fun q => Bool.eq_iff_iff.mpr (show q ∈ decode x ↔ q ∈ decode y by rw [e])

@[simp] theorem accepts_decode (D : Label Q) (x : Mask Q) :
    decode x ∈ accepts D ↔ D x = true :=
  ⟨fun ⟨_,e,h⟩ => decode_inj e ▸ h,fun h => ⟨x,rfl,h⟩⟩

@[simp] theorem accepts_codeSet (D : Set (Set Q)) : accepts (codeSet D) = D := by
  classical
  ext p
  rw [← decode_encode p,accepts_decode]
  simp [codeSet]

theorem accepts_inj : Injective (accepts (Q := Q)) := by
  intro x y h
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [← accepts_decode,← accepts_decode,h]

abbrev Bar (S Q : Type) := Label Q × S × Bool × Label Q
abbrev Annotated (S Q : Type) := Bar S Q × Mask Q

def along (A : Aut S Q) (w : ℕ → Bar S Q) (x : ℕ → Set Q) : Set Q :=
  {q | Track A (fun i => (w i).2.2.1) (fun i => (w i).2.1) x q}

def Safe (A : Aut S Q) (w : ℕ → Bar S Q) :=
  ∀ x : ℕ → Set Q, (∀ i, x i ∈ accepts (w i).2.2.2) → along A w x ∈ accepts (w 0).1

def Suffix (A : Aut S Q) (w : ℕ → Bar S Q) := ∀ n, Safe A (shift w n)

def symbolAt (A : Aut S Q) (v : ℕ → Annotated S Q) :=
  along A (Prod.fst ∘ v) (fun i => decode (v i).2)

variable [Fintype Q] [DecidableEq Q] {h : ℕ}

def stateTest (A : Program Bool S Q h) (q : Q) :
    Reader (Annotated S Q) (fun v => q ∈ symbolAt A.aut v) := by
  let step := fun p (a : Annotated S Q) t =>
    decide (∃ l : Bool → Q, A.test p a.1.2.1 l = true ∧ l a.1.2.2.1 = t ∧ a.2 (l (!a.1.2.2.1)) = true)
  apply (Reader.nondet q step A.aut.color h A.bound).relabel
  intro v
  simp only [step,decide_eq_true_eq,A.correct]
  rfl

def exactTest (A : Program Bool S Q h) (e : Enumeration Q) (x : Mask Q) :
    Reader (Annotated S Q) (fun v => symbolAt A.aut v = decode x) := by
  let test (q : Q) : Reader (Annotated S Q)
      (fun v => (q ∈ symbolAt A.aut v ↔ x q = true)) :=
    if a : x q = true then (stateTest A q).relabel (by simp [a])
    else (stateTest A q).neg.relabel (by simp [a])
  apply (Reader.every e.items test).relabel
  intro v
  exact ⟨fun g => Set.ext (fun q => g q (e.full q)),fun g q _ => by rw [g];rfl⟩

def unsafeTest (A : Program Bool S Q h) (e : Enumeration Q) :
    Reader (Bar S Q) (fun w => ¬Safe A.aut w) := by
  let C (x : Mask Q) := (exactTest A e x).both
    (Reader.initial (fun v : Annotated S Q => !(v.1.1 x)))
  let D := Reader.anyOf e.bits.items (P := fun x v =>
    symbolAt A.aut v = decode x ∧ (!((v 0).1.1 x)) = true) C
  apply (D.project (fun a s => a.2.2.2 s)).relabel
  intro w
  constructor
  · rintro ⟨s,legal,x,_,eq,neg⟩ safe
    have h := safe (fun i => decode (s i)) (fun i => (accepts_decode ..).mpr (legal i))
    change along A.aut w (fun i => decode (s i)) = decode x at eq
    rw [eq,accepts_decode] at h
    exact Bool.false_ne_true ((Bool.not_eq_true' _).mp neg |>.symm.trans h)
  intro no
  unfold Safe at no
  push Not at no
  obtain ⟨x,leg,fail⟩ := no
  let s := encode ∘ x
  let y := encode (along A.aut w x)
  have eq : decode ∘ s = x := funext fun i => decode_encode (x i)
  refine ⟨s,fun i => (accepts_decode ..).mp (by rw [show decode (s i) = x i from congrFun eq i]; exact leg i),
    y,e.bits.full y,?_,?_⟩
  · change along A.aut w (decode ∘ s) = decode y
    rw [eq,decode_encode]
  change (!((w 0).1 y)) = true
  simp only [Bool.not_eq_true',← Bool.not_eq_true,← accepts_decode,y,decode_encode]
  exact fail

def suffixTest (A : Program Bool S Q h) (e : Enumeration Q) :
    Reader (Bar S Q) (Suffix A.aut) :=
  (unsafeTest A e).somewhere.neg.relabel (by simp [Suffix])

end UPTA

