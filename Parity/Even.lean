module
public import Parity.Layered

@[expose] public section
namespace Parity

variable {D Q A R K : Type} {T : Term A} {g : A → Prop} {e b n w N : ℕ}

theorem compress_even [Nonempty R] [Nonempty K] [Fintype Q] (width : Fintype.card Q ≤ w)
    (even : e % 2 = 0) (dom : ∀ m, output (.count T) m ≤ e)
    (room : reachCap b w ≤ N) (ih : CompressTree D Q R (.count T) b n K) :
    CompressTree D Q R (.restart g e (.count T)) N n (Cells K w) := by
  intro E layers S I G V h
  obtain ⟨d,_,segments⟩ := layered_even_segments layers h even dom ih
  obtain ⟨top,r,high,mono,cut⟩ := minimum_rank T V d
  have bodies : Supply E g e (.count T) n b N K r top := by
    intro s θ le lt k fit
    let W := slice (.count T) V d (thresholdTest s θ)
    obtain ⟨⟨F,J,p⟩,restart⟩ := segments s θ k fit
    let ready := Reach (.count T) W
    have body : Defends E n F (fun x => thresholdTest s θ (r x k))
        (fun y => ready y ∧ thresholdTest s θ (r y (k+b+1))) J := by
      refine ⟨fun x v => p.init x ((cut x k s θ le lt).mp v),?_,p.infinite⟩
      intro x i q a m v o l
      have z := p.reply x i q a m v o l
      refine ⟨z.1,fun y u => ?_⟩
      obtain ⟨⟨a',t⟩,j⟩ := z.2 y u
      exact ⟨⟨a',(cut y _ s θ le lt).mpr t⟩,j⟩
    apply single_body (B := fun y => r y 0 < θ) body
    · intro x test
      obtain ⟨i,c,q,v,_⟩ := (cut x k s θ le lt).mp test
      exact ⟨_,_,v⟩
    · intro x a v o l
      obtain ⟨z,ok,u⟩ := restart x a v o l
      exact ⟨z,ok,fun y dest => (cut y 0 true θ le (by simp)).mpr (zero_request (u y dest))⟩
  have small : Thin w (fun _ : Place D Q => True) := by
    intro v
    simpa [row] using width
  obtain ⟨B⟩ := regional_defense layers mono bodies room small le_rfl
  have full := whole B (fun _ _ => trivial)
  refine ⟨_,_,fun x u => full.init x ⟨trivial,?_⟩,full.reply,full.infinite⟩
  apply (cut x 0 true top le_rfl (by simp)).mpr
  exact zero_request ⟨G.entry x,h.init x u,high _⟩

def Formed : Term A → Prop
  | .leaf .. => True
  | .sum T U => Formed T ∧ Formed U
  | .count T => Formed T
  | .restart _ e T =>
    Formed T ∧ (∀ m, output T m ≤ e) ∧ (e % 2 = 0 → ∃ U, T = .count U)

def widthSlots (w : ℕ) : Term A → Type
  | .leaf .. => Unit
  | .sum T U => widthSlots w T × widthSlots w U
  | .count T => Bool × widthSlots w T
  | .restart _ e T => if e % 2 = 0 then Cells (widthSlots w T) w else widthSlots w T

def copyBound (w : ℕ) : Term A → ℕ
  | .leaf .. => 1
  | .sum T U => copyBound w T * copyBound w U
  | .count T => 2 * copyBound w T
  | .restart _ e T => if e % 2 = 0 then cellCount (copyBound w T) w else copyBound w T

def capBound (w n : ℕ) : Term A → ℕ
  | .leaf .. => n
  | .sum T U => max (capBound w n T) (capBound w n U)
  | .count T => capBound w n T
  | .restart _ e T => if e % 2 = 0 then max n (reachCap (capBound w n T) w) else capBound w n T

theorem cap_ge (w n : ℕ) (T : Term A) : n ≤ capBound w n T := by
  induction T with
  | leaf => exact le_rfl
  | sum T U l _ => exact l.trans (le_max_left _ _)
  | count _ h => exact h
  | restart _ _ _ h => rw [capBound]; split <;> first | exact h | exact le_max_left _ _

def HasSize (I : Type) (k : ℕ) := ∃ f : Fintype I, @Fintype.card _ f = k

theorem slot_size (w : ℕ) (T : Term A) :
    Nonempty (widthSlots w T) ∧ HasSize (widthSlots w T) (copyBound w T) := by
  induction T with
  | leaf => exact ⟨⟨()⟩,inferInstanceAs (Fintype Unit),rfl⟩
  | sum T U l r =>
    obtain ⟨a,f,c⟩ := l
    obtain ⟨b,g,d⟩ := r
    rw [widthSlots,copyBound]
    exact ⟨inferInstance,inferInstance,by rw [Fintype.card_prod,c,d]⟩
  | count T h =>
    obtain ⟨a,f,c⟩ := h
    rw [widthSlots,copyBound]
    exact ⟨inferInstance,inferInstance,by rw [Fintype.card_prod,Fintype.card_bool,c]⟩
  | restart _ e T ih =>
    by_cases even : e % 2 = 0 <;> simp only [widthSlots,copyBound,even,↓reduceIte]
    · obtain ⟨a,f,c⟩ := ih
      rw [← c]
      exact ⟨cells_available w,cells_size w⟩
    · exact ih

theorem compress_formed [Fintype Q] [Nonempty R] (width : Fintype.card Q ≤ w)
    (formed : Formed T) (room : capBound w n T ≤ N) :
    CompressTree D Q R T N n (widthSlots w T) := by
  induction T generalizing N with
  | leaf g e => exact fun E _ => compress_leaf g e E
  | sum T U l r =>
    exact layered_compress_sum (l formed.1 ((le_max_left ..).trans room))
      (r formed.2 ((le_max_right ..).trans room))
  | count T ih =>
    exact layered_compress_count ((cap_ge w n T).trans room) (ih formed room)
  | restart g e T ih =>
    rw [capBound] at room
    rw [widthSlots]
    split
    · rename_i even
      rw [ite_eq_left even] at room
      obtain ⟨U,rfl⟩ := formed.2.2 even
      have : Nonempty (widthSlots w (.count U)) := (slot_size w (.count U)).1
      exact compress_even width even formed.2.1 ((le_max_right ..).trans room)
        (ih formed.1 le_rfl)
    · rename_i odd
      rw [ite_eq_right odd] at room
      exact layered_compress_odd g (by omega) formed.2.1 (ih formed.1 room)

theorem bounded_width [Fintype Q] [Nonempty R] {E : Arena (Place D Q) A R}
    (layers : Layered E) (width : Fintype.card Q ≤ w) (formed : Formed T)
    (room : capBound w n T ≤ N) :
    n ≤ capBound w n T ∧
    (∃ f : Fintype (widthSlots w T), @Fintype.card _ f = copyBound w T) ∧
    UniformGraph E T N n (widthSlots w T) :=
  ⟨cap_ge w n T,(slot_size w T).2,layered_simultaneous layers (compress_formed width formed room)⟩

end Parity
