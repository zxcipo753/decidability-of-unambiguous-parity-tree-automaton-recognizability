module
public import UPTA.Digits
public import UPTA.ThinInduction

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def Live (t : Tree Bool) : Addr → Prop
  | [] => True
  | _::v => Live t v ∧ t v = false

theorem live_append (t : Tree Bool) (v u) :
    Live t (u ++ v) ↔ Live t v ∧ Live (cone t v) u := by
  induction u with
  | nil => simp [Live]
  | cons d u ih => simp [Live,ih,cone,and_assoc]

theorem live_nodes {t : Tree Bool} {d : Bits} (a : d ∈ B₀ t) (n) :
    Live t (nodes d n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,a n⟩

theorem live_side {t : Tree Bool} {d : Bits} (a : d ∈ B₀ t) (n) :
    Live t (side d n) := ⟨live_nodes a n,a n⟩

namespace Square
variable {k : ℕ} [NeZero k]

def Copy (r : Tree (Point k)) := r [] = op (r [false]) (r [true])

def Shadow (t : Tree Bool) (r : Tree (Point k)) (b : Bool) :=
  alt b ∈ B₀ t → r [] b = chooseDigit (fun i => r (side (alt b) i) (alt b i))

def Rule (t : Tree Bool) (r : Tree (Point k)) :=
  (t [] = true → r [] = diagonal 0) ∧
    (t [] = false → Copy r ∧ ∀ b, Shadow t r b)

def Valid (t : Tree Bool) (r : Tree (Point k)) :=
  ∀ v, Live t v → Rule (cone t v) (cone r v)

def Evaluates (t : Tree Bool) (p : Point k) := ∃ r, Valid t r ∧ r [] = p
def Good (t : Tree Bool) (k : ℕ) [NeZero k] := ∃! p : Point k, Evaluates t p

variable {t : Tree Bool} {d : Bits} {r : Tree (Point k)}

theorem Valid.below (h : Valid t r) {v} (l : Live t v) : Valid (cone t v) (cone r v) := by
  intro w a
  rw [subcone,subcone];exact h _ ((live_append ..).mpr ⟨l,a⟩)

theorem Valid.root (h : Valid t r) : Rule t r := by
  simpa only [cone_root] using h [] trivial

omit [NeZero k] in
theorem Copy.atDir (e : Copy r) (b : Bool) : r [] b = r [b] (!b) := by
  rw [show r [] = _ from e];cases b <;> rfl

theorem predecessor {b} (c : Copy r) (h : Shadow (cone t [b]) (cone r [b]) (!b)) :
    Shadow t r b := by
  intro z
  have e : shift (alt b) 1 = alt (!b) := by
    funext i; simp only [shift,Nat.add_comm 1 i,alt_tail]
  have tail := derive_cone (t := t) (d := alt b) 1 0 z
  rw [e,show nodes (alt b) 1 = [b] by rfl] at tail
  have eh := h tail
  rw [cone_nil] at eh
  rw [c.atDir,eh,← digit_tail (fun i => r (side (alt b) i) (alt b i))]
  apply congrArg chooseDigit
  funext i
  change r (side (alt (!b)) i ++ [b]) (alt (!b) i) = r (side (alt b) (1+i)) (alt b (1+i))
  rw [side_add,e]
  exact congrArg (r (side (alt (!b)) i ++ [b])) (congrFun e i).symm

theorem Rule.shadow (h : Rule t r) (b) : Shadow t r b :=
  fun z => (h.2 (z 0)).2 b z

theorem fork_valid (z : t [] = false) (c : Copy r)
    (g : ∀ b, Valid (cone t [b]) (cone r [b])) : Valid t r := by
  intro v l
  induction v using List.reverseRecOn with
  | nil =>
    rw [cone_root,cone_root]
    exact ⟨fun e => by rw [e] at z;contradiction,fun _ => ⟨c,fun b =>
      predecessor c ((g b).root.shadow (!b))⟩⟩
  | append_singleton u b _ =>
    rw [← subcone,← subcone]
    exact g b u ((live_append ..).mp l).2

def stream (d : Bits) (r : Tree (Point k)) : StreamOf k := fun i => (d i,r (side d i))

theorem ray_forced (v : Valid t r) (z : d ∈ B₀ t) : r [] = value (stream d r) := by
  classical
  let w := stream d r
  funext b
  have c (i) : Copy (cone r (nodes d i)) := ((v _ (live_nodes z i)).2 (z i)).1
  by_cases existsDiff : ∃ i, differs w b i
  · let n := Nat.find existsDiff
    have req (i) (le : i ≤ n) : r [] b = r (nodes d i) (alt b i) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have e : d i = alt b i := not_not.mp (Nat.find_min existsDiff le)
        rw [ih (by omega),nodes,alt,← e];exact (c i).atDir _
    have h : d n ≠ alt b n := Nat.find_spec existsDiff
    have a : alt b n = !d n := by cases m : alt b n <;> cases j : d n <;> simp_all
    have q := req n le_rfl
    rw [a] at q
    change r [] b = value w b
    rw [value,dite_eq_left existsDiff,q]
    have off := (c n).atDir (!d n)
    rw [Bool.not_not] at off
    exact off
  have eq : d = alt b := funext fun i => not_not.mp (fun ne => existsDiff ⟨i,ne⟩)
  subst d
  rw [value_infinite _ b (fun _ => rfl)]
  exact (v.root.2 (z 0)).2 b z

theorem ray_valid (z : d ∈ B₀ t) (s : ∀ i, Valid (cone t (side d i)) (cone r (side d i)))
    (vals : ∀ i, r (nodes d i) = value (shift (stream d r) i)) : Valid t r := by
  classical
  let w := stream d r
  have cp (i) : Copy (cone r (nodes d i)) := by
    have e := rotate_stream (shift w i)
    rw [shifted_twice,← vals,← vals] at e
    change r (nodes d i) = ctx op (d i,r (side d i)) (r (nodes d (i+1))) at e
    rw [side,nodes] at e
    cases a : d i <;> rw [a] at e <;> exact e
  have shadows (i b) : Shadow (cone t (nodes d i)) (cone r (nodes d i)) b := by
    intro path
    by_cases e : ∀ j, d (i+j) = alt b j
    · rw [cone_nil,vals,value_infinite _ b e]
      apply congrArg chooseDigit
      funext j
      change r (side d (i+j)) (d (i+j)) = _
      rw [side_add,show shift d i = alt b from funext e,e]
      rfl
    push Not at e
    let n := Nat.find e
    have aux (j) (le : j ≤ n) :
        Shadow (cone t (nodes d (i+j))) (cone r (nodes d (i+j))) (alt b j) := by
      induction le using Nat.decreasingInduction with
      | self =>
        apply predecessor (cp _)
        have h : d (i+n) ≠ alt b n := Nat.find_spec e
        have a : alt b n = !d (i+n) := by cases m : alt b n <;> cases l : d (i+n) <;> simp_all
        rw [subcone,subcone,a]
        exact (s (i+n)).root.shadow _
      | of_succ j l ih =>
        have eq : d (i+j) = alt b j := not_not.mp (Nat.find_min e l)
        apply predecessor (cp _)
        rw [subcone,subcone,← eq]
        rw [← Nat.add_assoc,nodes,alt,← eq] at ih
        exact ih
    exact aux 0 (Nat.zero_le _) path
  intro v hv
  rcases locate d v with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · exact ⟨fun h => by have a := z i;rw [cone_nil,a] at h;contradiction,fun _ => ⟨cp i,shadows i⟩⟩
  rw [← subcone,← subcone]
  exact s i u ((live_append ..).mp hv).2

end Square
end UPTA

