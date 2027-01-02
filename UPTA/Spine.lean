module
public import UPTA.Constant
public import Mathlib.Data.List.Rotate

@[expose] public section
namespace UPTA
open Function Relation Set


variable {X V C : Type}

def Periodic (w : ℕ → C) := ∃ n, 0 < n ∧ ∀ i, w (i+n) = w i

def shift (w : ℕ → C) (n : ℕ) := fun i => w (n+i)

@[simp] theorem shift_zero (w : ℕ → C) : shift w 0 = w := by funext i; simp [shift]
theorem shifted_twice (w : ℕ → C) (n m : ℕ) : shift (shift w n) m = shift w (n+m) := by
  funext i; simp [shift,Nat.add_assoc]

theorem Periodic.shifted {w : ℕ → C} (p : Periodic w) (n : ℕ) : Periodic (shift w n) := by
  obtain ⟨m,h,e⟩ := p
  exact ⟨m,h,fun i => by simp only [shift,← Nat.add_assoc,e]⟩

def repeatWord (l : List C) (ne : l ≠ []) (i : ℕ) :=
  l[i % l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr ne))

theorem repeats {l : List C} (ne : l ≠ []) (i : ℕ) :
    shift (repeatWord l ne) (i+l.length) = shift (repeatWord l ne) i := by
  funext j
  simp [shift,repeatWord,Nat.add_right_comm i l.length j]

theorem periodic_word {l : List C} (ne : l ≠ []) : Periodic (repeatWord l ne) :=
  ⟨_,List.length_pos_iff.mpr ne,fun i => by simpa [shift] using congrFun (repeats ne i) 0⟩

abbrev Letter (X : Type) := Bool × X
def ctx (f : X → X → X) (c : Letter X) (x : X) :=
  if c.1 then f c.2 x else f x c.2

variable {f : X → X → X} {val : (ℕ → Letter X) → X}

def Rotates (f : X → X → X) (val : (ℕ → Letter X) → X) :=
  ∀ w, Periodic w → val w = ctx f (w 0) (val (shift w 1))

def Closed (f : X → X → X) (val : (ℕ → Letter X) → X) (S : Set X) :=
  (∀ x ∈ S, ∀ y ∈ S, f x y ∈ S) ∧
  ∀ w, Periodic w → (∀ i, (w i).2 ∈ S) → val w ∈ S

def Simple (f : X → X → X) (val : (ℕ → Letter X) → X) :=
  ∀ S, Closed f val S → S.Nonempty → ∀ x, x ∈ S

theorem rotate_at (rot : Rotates f val) {w : ℕ → Letter X} (per : Periodic w) (i : ℕ) :
    val (shift w i) = ctx f (w i) (val (shift w (i+1))) := by
  simpa only [shifted_twice,shift,Nat.add_zero] using rot _ (per.shifted i)

theorem ctx_onto [Nonempty X] (rot : Rotates f val) (mini : Simple f val) (a : X) :
    ∃ x y, f x y = a := by
  obtain ⟨b⟩ := ‹Nonempty X›
  apply mini {z | ∃ x y, f x y = z} _ ⟨_,b,b,rfl⟩ a
  refine ⟨fun x _ y _ => ⟨x,y,rfl⟩,fun w p _ => ?_⟩
  rw [rot w p]
  unfold ctx
  split <;> exact ⟨_,_,rfl⟩

theorem eval_product (h : C → X → X) (l : List C) (z : ℕ → X)
    (eq : ∀ i (hi : i < l.length), z i = h l[i] (z (i+1))) :
    product h l (z l.length) = z 0 := by
  induction l generalizing z with
  | nil => rfl
  | cons c l ih =>
    have e := ih (fun i => z (i+1)) (fun i hi => eq (i+1) (by simp [hi]))
    exact (congrArg (h c) e).trans (eq 0 (by simp)).symm

def Contexts (f : X → X → X) := range (product (ctx f))

theorem context_action [Nonempty X] (rot : Rotates f val) : Action (Contexts f) := by
  refine ⟨⟨[],rfl⟩,?_,?_⟩
  · rintro _ _ ⟨l,rfl⟩ ⟨r,rfl⟩
    exact ⟨_,prod_append _ _ _⟩
  rintro _ ⟨l,rfl⟩
  by_cases ne : l = []
  · subst l
    exact ⟨Classical.arbitrary X,rfl⟩
  let w := repeatWord l ne
  refine ⟨val (shift w 0),?_⟩
  have e := eval_product (ctx f) l (fun i => val (shift w i)) (by
    intro i hi
    simpa only [w,repeatWord,Nat.mod_eq_of_lt hi] using rotate_at rot (periodic_word ne) i)
  rw [show shift w l.length = shift w 0 by simpa only [Nat.zero_add] using repeats ne 0] at e
  exact e

variable {E : V → C → V → Prop}

theorem Walk.trace {x y : V} {l : List C} (h : Walk E x l y) :
    ∃ u : ℕ → V, u 0 = x ∧ u l.length = y ∧
      ∀ i (hi : i < l.length), E (u i) l[i] (u (i+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,fun _ hi => by simp at hi⟩
  | @cons v c t l w a _ ih =>
    obtain ⟨u,rfl,hu,p⟩ := ih
    refine ⟨fun i => match i with | 0 => v | i+1 => u i,rfl,hu,?_⟩
    rintro (_|i) hi
    · exact a
    exact p i (by simpa using hi)

theorem Walk.loop {x : V} {l : List C} (h : Walk E x l x) (ne : l ≠ []) :
    ∃ u : ℕ → V, u 0 = x ∧ (∀ i, u (i+l.length) = u i) ∧
      ∀ i, E (u i) (repeatWord l ne i) (u (i+1)) := by
  obtain ⟨v,hx,hy,p⟩ := h.trace
  have pos := List.length_pos_iff.mpr ne
  refine ⟨fun i => v (i % l.length),by simpa using hx,fun i => by simp,fun i => ?_⟩
  have eq : v ((i+1) % l.length) = v (i % l.length + 1) := by
    have lt := Nat.mod_lt i pos
    rw [← Nat.mod_add_mod]
    by_cases e : i % l.length + 1 = l.length
    · rw [e,Nat.mod_self,hx,hy]
    rw [Nat.mod_eq_of_lt (by omega : i % l.length + 1 < l.length)]
  dsimp only
  rw [eq]
  exact p _ (Nat.mod_lt i pos)

variable {D : V → Letter X → V → Prop} {p : V → X}

def Covers (f : X → X → X) (p : V → X) (D : V → Letter X → V → Prop) :=
  ∀ v x y, f x y = p v →
    (∃ u, D v (false,y) u ∧ p u = x) ∨ (∃ u, D v (true,x) u ∧ p u = y)

def Realizes (p : V → X) (D : V → Letter X → V → Prop) (val : (ℕ → Letter X) → X) :=
  ∃ (w : ℕ → Letter X) (u : ℕ → V), Periodic w ∧
    (∀ i, D (u i) (w i) (u (i+1))) ∧ ∀ i, p (u i) = val (shift w i)


-- Keep the finite word as data. Rotation alone need not identify a word with its powers.
namespace FiniteWord

variable {L : List (Letter X) → X}

def Rotation (f : X → X → X) (L : List (Letter X) → X) :=
  ∀ c l, L (c :: l) = ctx f c (L (l ++ [c]))

def Stable (f : X → X → X) (L : List (Letter X) → X) (S : Set X) :=
  (∀ x ∈ S, ∀ y ∈ S, f x y ∈ S) ∧
    ∀ w, w ≠ [] → (∀ c ∈ w, c.2 ∈ S) → L w ∈ S

def Minimal (f : X → X → X) (L : List (Letter X) → X) :=
  ∀ S, Stable f L S → S.Nonempty → ∀ x, x ∈ S

def Realization (p : V → X) (D : V → Letter X → V → Prop) (L : List (Letter X) → X) :=
  ∃ (w : List (Letter X)) (ne : w ≠ []) (u : ℕ → V),
    (∀ i, D (u i) (repeatWord w ne i) (u (i+1))) ∧ ∀ i, p (u i) = L (w.rotate i)

theorem step (rot : Rotation f L) {w : List (Letter X)} (ne : w ≠ []) (i : ℕ) :
    L (w.rotate i) = ctx f (repeatWord w ne i) (L (w.rotate (i+1))) := by
  have pos : 0 < (w.rotate i).length := by rw [List.length_rotate];exact List.length_pos_iff.mpr ne
  have h : repeatWord w ne i = (w.rotate i)[0] := by simp [repeatWord]
  rw [h,← List.rotate_rotate]
  generalize w.rotate i = t at pos ⊢
  cases t with
  | nil => contradiction
  | cons c l => simpa using rot c l

theorem onto [Nonempty X] (rot : Rotation f L) (mini : Minimal f L) (a : X) :
    ∃ x y, f x y = a := by
  obtain ⟨b⟩ := ‹Nonempty X›
  apply mini {z | ∃ x y, f x y = z} _ ⟨_,b,b,rfl⟩ a
  refine ⟨fun x _ y _ => ⟨x,y,rfl⟩,?_⟩
  rintro (_|⟨c,l⟩) ne _
  · contradiction
  rw [rot c l]
  unfold ctx
  split <;> exact ⟨_,_,rfl⟩

theorem fixed (rot : Rotation f L) {w : List (Letter X)} (ne : w ≠ []) :
    product (ctx f) w (L w) = L w := by
  have e := eval_product (ctx f) w (fun i => L (w.rotate i)) (by
    intro i hi
    simpa only [repeatWord,Nat.mod_eq_of_lt hi] using step rot ne i)
  simpa only [List.rotate_zero,List.rotate_length] using e

theorem action [Nonempty X] (rot : Rotation f L) : Action (Contexts f) := by
  refine ⟨⟨[],rfl⟩,?_,?_⟩
  · rintro _ _ ⟨l,rfl⟩ ⟨r,rfl⟩
    exact ⟨_,prod_append _ _ _⟩
  rintro _ ⟨l,rfl⟩
  by_cases ne : l = []
  · subst l;exact ⟨Classical.arbitrary X,rfl⟩
  exact ⟨_,fixed rot ne⟩

theorem follow_omitted (rot : Rotation f L) (cov : Covers f p D)
    {w : List (Letter X)} (ne : w ≠ []) (miss : ∀ c ∈ w, c.2 ∉ range p)
    (occ : L w ∈ range p) : Realization p D L := by
  let B := fun i => {v // p v = L (w.rotate i)}
  have next (i : ℕ) (b : B i) : ∃ a : B (i+1), D b.val (repeatWord w ne i) a.val := by
    have h := ((step rot ne i).symm.trans b.property.symm)
    have no := miss (repeatWord w ne i) (List.getElem_mem ..)
    generalize repeatWord w ne i = c at h no ⊢
    obtain ⟨d,s⟩ := c
    cases d with
    | false =>
      rcases cov _ _ _ h with ⟨u,e,r⟩|⟨u,_,r⟩
      · exact ⟨⟨u,r⟩,e⟩
      · exact (no ⟨u,r⟩).elim
    | true =>
      rcases cov _ _ _ h with ⟨u,_,r⟩|⟨u,e,r⟩
      · exact (no ⟨u,r⟩).elim
      · exact ⟨⟨u,r⟩,e⟩
  choose step ok using next
  obtain ⟨v,hv⟩ := occ
  let u : ∀ i, B i := Nat.rec (motive := B) ⟨v,by simpa only [List.rotate_zero] using hv⟩ step
  exact ⟨w,ne,fun i => (u i).val,fun i => ok i (u i),fun i => (u i).property⟩

theorem strong_spine [Finite X] [Nonempty V] (rot : Rotation f L) (mini : Minimal f L)
    (cov : Covers f p D) (compat : ∀ v c u, D v c u → ctx f c (p u) = p v)
    (strong : ∀ v u, ∃ l, Walk D v l u) : Realization p D L := by
  obtain ⟨o⟩ := ‹Nonempty V›
  have : Nonempty X := ⟨p o⟩
  by_contra fail
  have onto : Surjective p := by
    intro x
    by_contra nx
    have cl : Stable f L (range p)ᶜ := by
      constructor
      · rintro j hj k hk ⟨v,e⟩
        rcases cov _ _ _ e.symm with ⟨u,_,r⟩|⟨u,_,r⟩
        · exact hj ⟨u,r⟩
        exact hk ⟨u,r⟩
      exact fun _ per miss occ => fail (follow_omitted rot cov per miss occ)
    exact mini _ cl ⟨x,nx⟩ (p o) ⟨o,rfl⟩
  obtain ⟨x,y,h⟩ := FiniteWord.onto rot mini (p o)
  have edge : ∃ v c u, D v c u := by
    rcases cov _ _ _ h with ⟨u,e,_⟩|⟨u,e,_⟩ <;> exact ⟨_,_,_,e⟩
  obtain ⟨l,ne,walk,k⟩ := constant (action rot)
    (fun c => ⟨[c],rfl⟩) onto compat strong edge o
  obtain ⟨u,hu,period,steps⟩ := walk.loop ne
  apply fail
  refine ⟨l,ne,u,steps,fun i => ?_⟩
  have init : p (u 0) = L l := by rw [hu];exact (k _).symm.trans (fixed rot ne)
  have reduced (n) : u n = u (n % l.length) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases lt : n < l.length
      · rw [Nat.mod_eq_of_lt lt]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      have pos := List.length_pos_iff.mpr ne
      rw [Nat.add_comm,period,Nat.add_mod_right]
      exact ih _ (by omega)
  have back (j : ℕ) (hj : j ≤ l.length) : p (u j) = L (l.rotate j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [show u l.length = u 0 by simpa using period 0,List.rotate_length]
      exact init
    | of_succ j _ ih => rw [← compat _ _ _ (steps j),step rot ne j,← ih]
  rw [reduced i,← List.rotate_mod l i]
  exact back _ (Nat.mod_lt _ (List.length_pos_iff.mpr ne)).le

def Accessible (E : V → C → V → Prop) (u : V) := {v | ∃ l, Walk E u l v}

theorem spine [Finite X] [Finite V] [Nonempty V] (rot : Rotation f L) (mini : Minimal f L)
    (cov : Covers f p D) (compat : ∀ v c u, D v c u → ctx f c (p u) = p v) :
    Realization p D L := by
  obtain ⟨o,_,low⟩ := smallest (fun _ : V => True) ⟨Classical.arbitrary V,trivial⟩
    (fun v => (Accessible D v).ncard)
  let K := Accessible D o
  have : Nonempty ↥K := ⟨o,[],.nil _⟩
  let E : ↥K → Letter X → ↥K → Prop := fun v c u => D v c u
  have stay {v c w} (h : v ∈ K) (e : D v c w) : w ∈ K := by
    obtain ⟨_,t⟩ := h
    exact ⟨_,t.join (.cons e (.nil _))⟩
  have lift {v w l} (walk : Walk D v l w) (hv : v ∈ K) (hw : w ∈ K) :
      Walk E ⟨v,hv⟩ l ⟨w,hw⟩ := by
    induction walk with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e (ih (stay hv e) hw)
  have sc (v w : ↥K) : ∃ l, Walk E v l w := by
    have eq : Accessible D v.val = K := by
      refine eq_of_subset_of_ncard_le ?_ (low _ trivial)
      obtain ⟨_,t⟩ := v.property
      rintro x ⟨_,u⟩
      exact ⟨_,t.join u⟩
    obtain ⟨l,h⟩ := show w.val ∈ Accessible D v.val by rw [eq]; exact w.property
    exact ⟨l,lift h v.property w.property⟩
  have cover : Covers f (fun v : ↥K => p v) E := by
    intro v x y h
    rcases cov _ _ _ h with ⟨u,e,r⟩|⟨u,e,r⟩
    · exact Or.inl ⟨⟨u,stay v.property e⟩,e,r⟩
    exact Or.inr ⟨⟨u,stay v.property e⟩,e,r⟩
  obtain ⟨w,ne,u,path,eq⟩ := strong_spine rot mini cover
    (fun v c t e => compat v c t e) sc
  exact ⟨w,ne,fun i => u i,path,eq⟩

end FiniteWord

theorem word_of_period {w : ℕ → C} (per : Periodic w) :
    ∃ (l : List C) (ne : l ≠ []), repeatWord l ne = w := by
  obtain ⟨n,hn,e⟩ := per
  let l := List.ofFn (fun i : Fin n => w i.val)
  have len : l.length = n := List.length_ofFn
  have red (i) : w (i%n) = w i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases lt : i < n
      · rw [Nat.mod_eq_of_lt lt]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      rw [Nat.add_comm,e,Nat.add_mod_right];exact ih _ (by omega)
  refine ⟨l,List.length_pos_iff.mp (len.symm ▸ hn),?_⟩
  funext i
  simp [repeatWord,l,red]

theorem repeat_rotate {l : List C} (ne : l ≠ []) (i : ℕ) :
    repeatWord (l.rotate i) (mt List.rotate_eq_nil_iff.mp ne) = shift (repeatWord l ne) i := by
  funext j
  simp [shift,repeatWord,Nat.add_comm]

theorem spine [Finite X] [Finite V] [Nonempty V] (rot : Rotates f val) (mini : Simple f val)
    (cov : Covers f p D) (compat : ∀ v c u, D v c u → ctx f c (p u) = p v) :
    Realizes p D val := by
  classical
  let L := fun l : List (Letter X) => if h : l ≠ [] then val (repeatWord l h) else p (Classical.arbitrary V)
  have val_eq {l : List (Letter X)} (ne : l ≠ []) (i) :
      L (l.rotate i) = val (shift (repeatWord l ne) i) := by
    unfold L
    rw [dite_eq_left (mt List.rotate_eq_nil_iff.mp ne),repeat_rotate]
  have rot' : FiniteWord.Rotation f L := by
    intro c l
    have e := val_eq (List.cons_ne_nil c l) 1
    simp only [List.rotate_cons_succ,List.rotate_zero] at e
    rw [e]
    simpa [L,repeatWord] using rot _ (periodic_word (List.cons_ne_nil c l))
  have mini' : FiniteWord.Minimal f L := by
    intro T cl h
    apply mini T _ h
    refine ⟨cl.1,?_⟩
    intro w per side
    obtain ⟨l,ne,rfl⟩ := word_of_period per
    have g := cl.2 l ne (by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
      simpa only [repeatWord,Nat.mod_eq_of_lt hi] using side i)
    simpa only [L,dite_eq_left ne] using g
  obtain ⟨l,ne,u,path,sym⟩ := FiniteWord.spine rot' mini' cov compat
  exact ⟨_,u,periodic_word ne,path,fun i => (sym i).trans (val_eq ne i)⟩

end UPTA
