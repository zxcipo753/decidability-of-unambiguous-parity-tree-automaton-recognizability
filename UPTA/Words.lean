module
public import UPTA.Tracks
public import UPTA.Membership

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


open Parity.Effective

def history (x : Q) (f : Q → S → Q) (w : ℕ → S) : ℕ → Q :=
  Nat.rec x (fun i y => f y (w i))

structure Reader (S : Type) (L : (ℕ → S) → Prop) where
  State : Type
  [finite : Fintype State]
  [deq : DecidableEq State]
  start : State
  step : State → S → State
  color : State → ℕ
  bound : ℕ
  cap : ∀ q, color q < bound
  exactRun : ∀ w v, v 0 = start → (∀ i, v (i+1) = step (v i) (w i)) →
    (Wins (color ∘ v) ↔ L w)

attribute [instance] Reader.finite Reader.deq

namespace Reader
variable {L M : (ℕ → S) → Prop}

def relabel (A : Reader S L) (h : ∀ w, L w ↔ M w) : Reader S M :=
  { A with exactRun := fun w v a b => (A.exactRun w v a b).trans (h w) }

def neg (A : Reader S L) : Reader S (fun w => ¬L w) :=
  { A with color := fun x => A.color x + 1
           bound := A.bound+1
           cap := fun x => Nat.succ_lt_succ (A.cap x)
           exactRun := fun w v a b =>
             (Parity.Effective.flip (a := A.color ∘ v) (fun i => (A.cap (v i)).le)).trans
               (not_congr (A.exactRun w v a b)) }

def compile [Fintype Q] [DecidableEq Q] {n : ℕ} (F : Choices S Q n)
    (e : ∀ w, Admits F w ↔ L w) : Reader S L where
  State := Atlas Q n
  start := (determinize F).init
  step := (determinize F).step
  color u := ((determinize F).color u).val
  bound := 2*Depth Q Empty n+1
  cap u := ((determinize F).color u).isLt
  exactRun w v a b := (scans_iff _ w v a b).symm.trans ((determinize_iff _ _).trans (e w))

def deterministic (init : Q) (step : Q → S → Q) (p : Q → ℕ)
    [Fintype Q] [DecidableEq Q] (n : ℕ) (bd : ∀ q, p q < n) :
    Reader S (fun w => Wins (p ∘ history init step w)) where
  State := Q
  start := init
  step := step
  color := p
  bound := n
  cap := bd
  exactRun w v a b := by
    have e : v = history init step w := by
      funext i
      induction i with
      | zero => exact a
      | succ i ih => rw [b,ih];rfl
    rw [e]

def both (A : Reader S L) (B : Reader S M) : Reader S (fun w => L w ∧ M w) := by
  let T := A.State × B.State
  let p := fun x : T => A.color x.1
  let q := fun x : T => B.color x.2
  let b := max A.bound B.bound
  let U := pairChoices (restrictPairs (reject p q) (tests b))
  let D := determinize U
  let init := ((A.start,B.start),D.init)
  let step := fun (x : T × _) (a : S) =>
    ((A.step x.1.1 a,B.step x.1.2 a),D.step x.2 x.1)
  refine ⟨T × Atlas (Option (↥(tests b))) 4,init,step,fun x => (D.color x.2).val+1,
    2*Depth (Option (↥(tests b))) Empty 4+2,fun x => Nat.succ_lt_succ (D.color x.2).isLt,?_⟩
  intro w v start path
  let u := Prod.fst ∘ v
  let z := Prod.snd ∘ v
  have r : Scans D u ↔ ¬ (Wins (p ∘ u) ∧ Wins (q ∘ u)) := by
    unfold D U
    rw [determinize_iff,pairs_iff,← reject_iff (u := p) (v := q) (a := u) (h := b)
      (fun i => (A.cap (u i).1).le.trans (le_max_left ..))
      (fun i => (B.cap (u i).2).le.trans (le_max_right ..))]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,m,h⟩ => ⟨⟨i,m⟩,h⟩⟩
  have a := A.exactRun w (Prod.fst ∘ u) (congrArg (fun x => x.1.1) start)
    (fun i => congrArg (fun x => x.1.1) (path i))
  have c := B.exactRun w (Prod.snd ∘ u) (congrArg (fun x => x.1.2) start)
    (fun i => congrArg (fun x => x.1.2) (path i))
  have s := scans_iff D u z (congrArg Prod.snd start) (fun i => congrArg Prod.snd (path i))
  exact (Parity.Effective.flip (a := fun i => (D.color (z i)).val) (fun _ => (D.color _).isLt.le)).trans
    ((not_congr (s.symm.trans r)).trans (not_not.trans (and_congr a c)))

def either (A : Reader S L) (B : Reader S M) : Reader S (fun w => L w ∨ M w) :=
  (A.neg.both B.neg).neg.relabel (fun _ => by tauto)

theorem win_const {p : ℕ → ℕ} (k n : ℕ) (h : ∀ j ≥ n, p j = k) :
    Wins p ↔ k % 2 = 0 := by
  have peak : Peak p k := ⟨⟨n,fun j e => (h j e).le⟩,fun i =>
    ⟨max n i,le_max_right ..,h _ (le_max_left ..)⟩⟩
  exact ⟨fun ⟨_,e,g⟩ => peak_unique g peak ▸ e,fun a => ⟨k,a,peak⟩⟩

def initial (f : S → Bool) : Reader S (fun w => f (w 0) = true) where
  State := Option Bool
  start := none
  step x s := some (x.getD (f s))
  color x := if x = some true then 0 else 1
  bound := 2
  cap _ := by split <;> decide
  exactRun w v init path := by
    have eq (i) : v (i+1) = some (f (w 0)) := by
      induction i with
      | zero => rw [path,init];rfl
      | succ i ih => rw [path,ih];rfl
    apply (win_const (if f (w 0) then 0 else 1) 1 ?_).trans
    · cases f (w 0) <;> decide
    rintro (_|i) h
    · omega
    simp [eq]

def always (S : Type) : Reader S (fun _ => True) :=
  (initial (fun _ => true)).relabel (by simp)

def every (l : List I) {P : I → (ℕ → S) → Prop} (A : ∀ i, Reader S (P i)) :
    Reader S (fun w => ∀ i ∈ l, P i w) :=
  match l with
  | [] => (always S).relabel (by simp)
  | i::is => ((A i).both (every is A)).relabel (by simp)

def anyOf (l : List I) {P : I → (ℕ → S) → Prop} (A : ∀ i, Reader S (P i)) :
    Reader S (fun w => ∃ i ∈ l, P i w) :=
  (every l (P := fun i w => ¬P i w) (fun i => (A i).neg)).neg.relabel (by simp)

def project [Fintype I] {P : (ℕ → S × I) → Prop} (A : Reader (S × I) P)
    (legal : S → I → Bool) :
    Reader S (fun w => ∃ s : ℕ → I, (∀ i, legal (w i) (s i) = true) ∧ P (fun i => (w i,s i))) := by
  let F : Choices S A.State A.bound :=
    ⟨A.start,fun q a r k => decide (A.color q = k.val ∧
      ∃ i, legal a i = true ∧ r = A.step q (a,i))⟩
  apply compile F
  intro w
  constructor
  · rintro ⟨v,c,e,h,g⟩
    simp only [F,decide_eq_true_eq] at h
    choose eq s le st using h
    exact ⟨s,le,(A.exactRun _ v e st).mp (by simpa only [comp_def,eq] using g)⟩
  rintro ⟨s,le,p⟩
  let v := history A.start A.step (fun i => (w i,s i))
  exact ⟨v,fun i => ⟨_,A.cap (v i)⟩,rfl,fun i => decide_eq_true ⟨rfl,s i,le i,rfl⟩,
    (A.exactRun _ v rfl (fun _ => rfl)).mpr p⟩

end Reader
end UPTA

