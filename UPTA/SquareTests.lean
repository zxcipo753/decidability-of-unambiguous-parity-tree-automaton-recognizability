module
public import UPTA.Digits

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def Nonconstant {X : Type} (g : X → X) := ∃ x y, g x ≠ g y

variable {X : Type}

def Powers (f : X → X → X) :=
  ∀ d, ∃ h ∈ Contexts f, ∃ s, Nonconstant ((h ∘ ctx f (d,s))^[Nat.card X])

def Active (f : X → X → X) : ℕ → X → (X → X) → Prop
  | 0,_,g => g ∈ Contexts f ∧ Nonconstant g
  | n+1,p,g => Active f n p g ∧ ∀ x y, f x y = p →
      Active f n x (g ∘ ctx f (false,y)) ∨ Active f n y (g ∘ ctx f (true,x))

def Survives (f : X → X → X) (p : X) (g : X → X) := ∀ n, Active f n p g
def Extensions (f : X → X → X) := ∀ p, Survives f p id
def Exits (f : X → X → X) :=
  ∀ d s, ∃ p, ctx f (d,s) p = p ∧ Survives f s (ctx f (!d,p))

def Coverage (M : Set (X → X)) :=
  ∃ e ∈ M, (∀ x, e (e x) = e x) ∧ Nonconstant e ∧ ∃ a ∈ range e, ∀ z ∈ range e, z ≠ a →
    ∀ p, ∃ t ∈ M, t a = p ∧ ∃ b ∈ M, b (t a) = a ∧ b (t z) = z

namespace Square
variable {k : ℕ}

def Copies (g : Point k → Point k) :=
  ∀ b, (∃ i, ∀ x, g x b = x i) ∨ ∃ c, ∀ x, g x b = c

theorem copies {g : Point k → Point k} (h : g ∈ Contexts op) : Copies g := by
  obtain ⟨w,rfl⟩ := h
  induction w with
  | nil => exact fun b => Or.inl ⟨b,fun _ => rfl⟩
  | cons c w ih =>
    intro b
    by_cases eq : b = c.1
    · subst b;simpa only [product,comp_apply,image_digit] using ih (!c.1)
    have e : b = !c.1 := by cases b <;> cases k : c.1 <;> simp_all
    subst b
    exact Or.inr ⟨_,fun x => off_digit c _⟩

theorem reads {g : Point k → Point k} (m : g ∈ Contexts op) (h : Nonconstant g) :
    ∃ d i, ∀ x, g x d = x i := by
  obtain ⟨x,y,ne⟩ := h
  by_contra no
  apply ne
  funext b
  rcases copies m b with j|⟨c,e⟩
  · exact (no ⟨b,j⟩).elim
  exact (e x).trans (e y).symm

theorem differ (hk : 2 ≤ k) (x : Fin k) : ∃ y : Fin k, y ≠ x := by
  by_cases e : x.val = 0
  · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val h; simp [e] at this⟩
  exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h.symm)⟩

theorem test_nonconstant (hk : 2 ≤ k) {g : Point k → Point k} (d i : Bool)
    (copy : ∀ x, g x d = x i) : Nonconstant g := by
  let c : Fin k := ⟨0,by omega⟩
  obtain ⟨b,h⟩ := differ hk c
  refine ⟨diagonal b,diagonal c,fun e => h ?_⟩
  exact (copy (diagonal b)).symm.trans ((congrFun e d).trans (copy (diagonal c)))

theorem powers (hk : 2 ≤ k) : Powers (op (k := k)) := by
  intro d
  let v := diagonal (⟨0,by omega⟩ : Fin k)
  let g := ctx op (!d,v) ∘ ctx op (d,v)
  have same (x) : g x (!d) = x (!d) := by cases d <;> rfl
  have iter (n : ℕ) (x) : g^[n] x (!d) = x (!d) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',same,ih]
  exact ⟨ctx op (!d,v),⟨[(!d,v)],rfl⟩,v,test_nonconstant hk _ _ (iter _)⟩

theorem survives (hk : 2 ≤ k) (n) (p : Point k) (g) (m : g ∈ Contexts op)
    (e : Nonconstant g) : Active op n p g := by
  have : NeZero k := ⟨by omega⟩
  induction n generalizing p g with
  | zero => exact ⟨m,e⟩
  | succ n ih =>
    refine ⟨ih p g m e,fun x y _ => ?_⟩
    obtain ⟨d,i,read⟩ := reads m e
    have step (z : Point k) (v : Point k) : Active op n z (g ∘ ctx op (i,v)) := by
      have ctxM : ctx op (i,v) ∈ Contexts op := ⟨[(i,v)],rfl⟩
      apply ih _ _ ((context_action rotation).mul m ctxM)
      exact test_nonconstant hk d (!i) (fun _ => (read _).trans (image_digit (i,v) _))
    cases i
    · exact Or.inl (step _ _)
    exact Or.inr (step _ _)

theorem extensions (hk : 2 ≤ k) : Extensions (op (k := k)) :=
  fun p n => survives hk n p _ ⟨[],rfl⟩ (test_nonconstant hk false false (fun _ => rfl))

theorem exits (hk : 2 ≤ k) : Exits (op (k := k)) := by
  intro d s
  let p := diagonal (s d)
  refine ⟨p,by cases d <;> apply funext <;> intro b <;> cases b <;> rfl,fun n => ?_⟩
  exact survives hk n s _ ⟨[(!d,p)],rfl⟩ (test_nonconstant hk (!d) (!(!d)) (image_digit (!d,p)))

theorem close_neighbor {e : Point k → Point k} (m : e ∈ Contexts op) (g : Nonconstant e)
    {a} (h : a ∈ range e) : ∃ z ∈ range e, z ≠ a ∧ ∃ d, ∀ i, a i ≠ z i → i = d := by
  obtain ⟨w,rfl⟩ := m
  obtain ⟨b,rfl⟩ := h
  cases w with
  | nil =>
    obtain ⟨x,y,n⟩ := g
    change x ≠ y at n
    obtain ⟨c,nc⟩ : ∃ c : Fin k, c ≠ b false := by
      by_contra! all
      exact n (funext fun i => (all _).trans (all _).symm)
    refine ⟨_,⟨pair c (b true),rfl⟩,fun e => nc (congrFun e false),false,?_⟩
    rintro (_|_) l
    · rfl
    exact (l rfl).elim
  | cons c w =>
    let f := product (ctx op) (c::w)
    obtain ⟨x,y,n⟩ := g
    obtain ⟨v,nv⟩ : ∃ v, f v ≠ f b := by
      by_cases e : f x = f b
      · exact ⟨y,fun p => n (e.trans p.symm)⟩
      exact ⟨x,e⟩
    refine ⟨_,⟨v,rfl⟩,nv,c.1,fun i a => ?_⟩
    by_contra no
    have e : i = !c.1 := by cases i <;> cases l : c.1 <;> simp_all
    subst i
    exact a ((off_digit c _).trans (off_digit c _).symm)

theorem no_coverage (hk : 2 ≤ k) : ¬Coverage (Contexts (op (k := k))) := by
  rintro ⟨e,m,_,g,a,h,full⟩
  obtain ⟨z,hz,ne,d,one⟩ := close_neighbor m g h
  obtain ⟨c,hc⟩ := differ hk (a d)
  obtain ⟨t,mt,p,b,_,u,v⟩ := full z hz ne (diagonal c)
  have diff : t a ≠ t z := fun eq => ne (v.symm.trans ((congrArg b eq.symm).trans u))
  apply diff
  funext i
  rcases copies mt i with ⟨j,r⟩|⟨_,r⟩
  · rw [r,r]
    by_contra k
    have eq := one j k
    subst j
    exact hc ((congrFun p i).symm.trans (r a))
  exact (r _).trans (r _).symm

end Square
end UPTA

