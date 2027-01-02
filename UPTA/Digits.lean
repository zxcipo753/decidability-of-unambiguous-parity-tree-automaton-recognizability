module
public import UPTA.Subalgebra
public import UPTA.Tracks
public import Mathlib.Data.Fin.Basic

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Square

abbrev Point (k : ℕ) := Bool → Fin k
variable {k : ℕ}

def op (x y : Point k) : Point k := pair (x true) (y false)

theorem image_digit (c : Letter (Point k)) (x : Point k) :
    ctx op c x c.1 = x (!c.1) := by rcases c with ⟨(_|_),s⟩ <;> rfl
theorem off_digit (c : Letter (Point k)) (x : Point k) :
    ctx op c x (!c.1) = c.2 c.1 := by rcases c with ⟨(_|_),s⟩ <;> rfl

def alt (b : Bool) : Bits
  | 0 => b
  | i+1 => !(alt b i)

@[simp] theorem alt_tail (b i) : alt b (i+1) = alt (!b) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [alt,ih];rfl

theorem alt_add (b n i) : alt b (n+i) = alt (alt b n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,alt,ih];rfl

theorem alt_per (b : Bool) : Periodic (alt b) :=
  ⟨2,by decide,fun i => by rw [alt,alt,Bool.not_not]⟩

variable [NeZero k]

def inc (c : Fin k) : Fin k := ⟨(c.val+1)%k,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩

def recurrent (z : ℕ → Fin k) (i : ℕ) := Often fun n => (z n).val = i

open Classical in
noncomputable def chooseDigit (z : ℕ → Fin k) : Fin k :=
  if h : ∃ i, recurrent z i then
    inc ⟨Nat.find h,by
      obtain ⟨j,_,e⟩ := Nat.find_spec h 0
      rw [← e];exact (z j).isLt⟩
  else 0

theorem digit_tail (z : ℕ → Fin k) : chooseDigit (shift z 1) = chooseDigit z := by
  classical
  have e : recurrent (shift z 1) = recurrent z := by
    funext i
    apply propext
    constructor
    · intro h n
      obtain ⟨m,b,a⟩ := h n
      exact ⟨1+m,by omega,a⟩
    intro h n
    obtain ⟨m,b,a⟩ := h (1+n)
    exact ⟨m-1,by omega,by simp only [shift,Nat.add_sub_of_le (by omega : 1 ≤ m)];exact a⟩
  unfold chooseDigit
  split <;> split
  · rename_i h g
    apply congrArg inc
    apply Fin.ext
    change Nat.find h = Nat.find g
    exact le_antisymm (Nat.find_min' h (by rw [e];exact Nat.find_spec g))
      (Nat.find_min' g (by rw [← e];exact Nat.find_spec h))
  · rename_i h no;rw [e] at h;contradiction
  · rename_i no h;rw [e] at no;contradiction
  rfl

theorem digit_const (c : Fin k) : chooseDigit (fun _ => c) = inc c := by
  classical
  have h : ∃ i, recurrent (fun _ => c) i := ⟨c.val,fun n => ⟨n,le_rfl,rfl⟩⟩
  rw [chooseDigit,dite_eq_left h]
  apply congrArg inc
  exact Fin.ext (Nat.find_spec h 0).choose_spec.2.symm

abbrev StreamOf (k) := ℕ → Letter (Point k)

def other (w : StreamOf k) (i) := (w i).2 (w i).1
def differs (w : StreamOf k) (b : Bool) (i : ℕ) := (w i).1 ≠ alt b i

open Classical in
noncomputable def value (w : StreamOf k) : Point k := fun b =>
  if h : ∃ i, differs w b i then other w (Nat.find h) else chooseDigit (other w)

theorem value_off (w : StreamOf k) (b) (h : b ≠ (w 0).1) : value w b = other w 0 := by
  classical
  have e : ∃ i, differs w b i := ⟨0,h.symm⟩
  have z : Nat.find e = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' e (show differs w b 0 from h.symm))
  rw [value,dite_eq_left e,z]

theorem value_on (w : StreamOf k) (b) (e : (w 0).1 = b) :
    value w b = value (shift w 1) (!b) := by
  classical
  have trans (i) : differs w b (i+1) ↔ differs (shift w 1) (!b) i := by
    simp only [differs,shift,alt_tail,Nat.add_comm 1 i]
  have nz : ¬differs w b 0 := fun no => no e
  by_cases g : ∃ i, differs (shift w 1) (!b) i
  · have h : ∃ i, differs w b i := ⟨_,(trans _).mpr (Nat.find_spec g)⟩
    have p : Nat.find h = 1 + Nat.find g := by
      have a := Nat.find_min' h ((trans _).mpr (Nat.find_spec g))
      have l : 0 < Nat.find h := Nat.pos_of_ne_zero (fun z => nz (z ▸ Nat.find_spec h))
      have t : differs w b (Nat.find h-1+1) := by rw [Nat.sub_add_cancel l];exact Nat.find_spec h
      have m := Nat.find_min' g ((trans _).mp t)
      omega
    rw [value,value,dite_eq_left g,dite_eq_left h,p];rfl
  have no : ¬∃ i, differs w b i := by
    rintro ⟨(_|i),x⟩
    · exact nz x
    exact g ⟨i,(trans i).mp x⟩
  rw [value,value,dite_eq_right no,dite_eq_right g]
  exact (digit_tail _).symm

theorem value_infinite (w : StreamOf k) (b) (e : ∀ i, (w i).1 = alt b i) :
    value w b = chooseDigit (other w) := by
  classical
  exact dite_eq_right (fun ⟨i,h⟩ => h (e i))

theorem rotate_stream (w : StreamOf k) :
    value w = ctx op (w 0) (value (shift w 1)) := by
  funext b
  by_cases h : (w 0).1 = b
  · subst b
    rw [image_digit,value_on _ _ rfl]
  have a : b = !(w 0).1 := by cases b <;> cases j : (w 0).1 <;> simp_all
  rw [value_off w b (Ne.symm h),a,off_digit];rfl

theorem rotation : Rotates (op (k := k)) value := fun w _ => rotate_stream w

def diagonal (c : Fin k) : Point k := fun _ => c

omit [NeZero k] in
theorem onto (x : Point k) : ∃ u v, op u v = x :=
  ⟨diagonal (x false),diagonal (x true),funext fun b => by cases b <;> rfl⟩

theorem simple : Simple (op (k := k)) value := by
  rintro T ⟨a,p⟩ ⟨x,h⟩ y
  have first : diagonal (x true) ∈ T := by
    have e : op x (op x x) = diagonal (x true) := funext fun d => by cases d <;> rfl
    rw [← e]; exact a _ h _ (a _ h _ h)
  have advance (c : Fin k) (e : diagonal c ∈ T) : diagonal (inc c) ∈ T := by
    let w : StreamOf k := fun i => (alt false i,diagonal c)
    have per : Periodic w := (alt_per false).map (fun b => (b,diagonal c))
    have g := p w per (fun _ => e)
    have z : value w false = inc c :=
      (value_infinite w false (fun _ => rfl)).trans (digit_const c)
    have b := a _ (a _ g _ g) _ g
    have eq : op (op (value w) (value w)) (value w) = diagonal (value w false) := by
      funext d; cases d <;> rfl
    rw [eq,z] at b;exact b
  have all (i : ℕ) : diagonal (⟨((x true).val + i)%k,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ : Fin k) ∈ T := by
    induction i with
    | zero => simpa [Nat.mod_eq_of_lt (x true).isLt] using first
    | succ i ih =>
      have z := advance _ ih
      simpa only [inc,Nat.mod_add_mod,Nat.add_assoc] using z
  have each (c : Fin k) : diagonal c ∈ T := by
    have z := all (k-(x true).val+c.val)
    simpa [show (x true).val+(k-(x true).val+c.val) = k+c.val by omega,
      Nat.mod_eq_of_lt c.isLt] using z
  have eq : op (diagonal (y false)) (diagonal (y true)) = y := funext fun b => by cases b <;> rfl
  exact eq ▸ a _ (each (y false)) _ (each (y true))

end Square
end UPTA

