module
public import UPTA.Logic

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace MSO

-- Variables use de Bruijn indices. A node variable is its singleton set.
-- Equality of nodes is mutual inclusion. Membership is inclusion of a singleton.
inductive Formula : ℕ → Type
  | sub {n} (x y : Fin n) : Formula n
  | child {n} (d : Bool) (x y : Fin n) : Formula n
  | root {n} (x : Fin n) : Formula n
  | leaf {n} (x : Fin n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | neg {n} (p : Formula n) : Formula n
  | exSet {n} (p : Formula (n+1)) : Formula n
  | exNode {n} (p : Formula (n+1)) : Formula n

abbrev LetterAt (n) := Bool × (Fin n → Bool)
variable {n : ℕ}

def addVar (a : LetterAt n × Bool) : LetterAt (n+1) :=
  (a.1.1,Fin.cases a.2 a.1.2)

def bind (t : Tree (LetterAt n)) (x : Tree Bool) : Tree (LetterAt (n+1)) :=
  fun v => addVar (t v,x v)

def Holds : {n : ℕ} → Formula n → Tree (LetterAt n) → Prop
  | _,.sub x y,t => ∀ v, (t v).2 x = true → (t v).2 y = true
  | _,.child d x y,t => ∀ v, (t v).2 x = true → (t (d::v)).2 y = true
  | _,.root x,t => (t []).2 x = true
  | _,.leaf x,t => ∀ v, (t v).2 x = true → (t v).1 = true
  | _,.conj p q,t => Holds p t ∧ Holds q t
  | _,.neg p,t => ¬Holds p t
  | _,.exSet p,t => ∃ X : Tree Bool, ActiveSet (Prod.fst ∘ t) X ∧ Holds p (bind t X)
  | _,.exNode p,t => ∃ v, Live (Prod.fst ∘ t) v ∧ Holds p (bind t (flag v))

theorem Recognized.congr {L M : Language S} (a : Recognized L) (e : M = L) : Recognized M := e.symm ▸ a

theorem translate (p : Formula n) : Recognized (Holds p) := by
  induction p with
  | @sub n x y => exact everywhere (fun a : LetterAt n => a.2 x = true → a.2 y = true)
  | @child n d x y =>
    exact localRule (fun (a : LetterAt n) b => a.2 x = true → (b d).2 y = true)
  | @root n x => exact first (fun a : LetterAt n => a.2 x = true)
  | @leaf n x => exact everywhere (fun a : LetterAt n => a.2 x = true → a.1 = true)
  | conj _ _ h g => exact h.inter g
  | neg _ h => exact h.compl
  | @exSet n _ h =>
    exact project ((active_regular (fun a : LetterAt n × Bool => a.1.1) Prod.snd).inter
      (h.pullback addVar))
  | @exNode n p h =>
    have a := active_regular (fun a : LetterAt n × Bool => a.1.1) Prod.snd
    have b := one_regular.pullback (@Prod.snd (LetterAt n) Bool)
    have reg := project ((a.inter b).inter (h.pullback addVar))
    apply Recognized.congr reg
    ext t
    change (∃ v, Live (Prod.fst ∘ t) v ∧ Holds p (bind t (flag v))) ↔
      ∃ x : Tree Bool, (ActiveSet (Prod.fst ∘ t) x ∧ One x) ∧ Holds p (bind t x)
    constructor
    · rintro ⟨v,g,q⟩
      exact ⟨flag v,⟨fun u e => (flag_iff ..).mp e ▸ g,one_iff.mpr ⟨v,rfl⟩⟩,q⟩
    rintro ⟨x,⟨g,e⟩,q⟩
    obtain ⟨v,rfl⟩ := one_iff.mp e
    exact ⟨v,g v (by simp),q⟩

abbrev Ranked := Tree Bool
abbrev Flagged := Bool × Bool

def withFlag (t : Ranked) (x : Tree Bool) : Tree Flagged := fun v => (t v,x v)
def blank (t : Ranked) := withFlag t (fun _ => false)
def pointed (t : Ranked) (v : Addr) := withFlag t (flag v)
def Leaf (t : Ranked) (v : Addr) := Live t v ∧ t v = true

def Satisfies (p : Formula 1) (t : Ranked) (v : Addr) :=
  Holds p (fun w => (t w,fun _ => flag v w))

def Chooses (p : Formula 1) :=
  ∀ t, Thin t → ∃! v, Leaf t v ∧ Satisfies p t v

theorem flagged_formula (p : Formula 1) :
    ∃ (Q : Type) (_ : Finite Q) (A : Aut Flagged Q), ∀ t v,
      Lang A (pointed t v) ↔ Satisfies p t v := by
  obtain ⟨Q,f,A,e⟩ := (translate p).pullback (fun a : Flagged => (a.1,fun _ => a.2))
  exact ⟨Q,f,A,fun t v => by rw [e];rfl⟩

end MSO
end UPTA

