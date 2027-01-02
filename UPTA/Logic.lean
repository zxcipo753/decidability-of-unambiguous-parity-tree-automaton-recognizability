module
public import UPTA.Unions
public import UPTA.Evaluation

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace MSO

theorem project {L : Language (S × Bool)} (h : Recognized L) :
    Recognized {t : Tree S | ∃ x : Tree Bool, (fun v => (t v,x v)) ∈ L} := by
  obtain ⟨Q,f,A,rfl⟩ := h
  let B : Aut S Q := ⟨A.start,A.color,fun q a l => ∃ b, A.edge q (a,b) l⟩
  refine ⟨Q,f,B,funext fun t => propext ⟨?_,?_⟩⟩
  · rintro ⟨r,⟨i,h⟩,w⟩
    choose b e using h
    exact ⟨b,r,⟨i,e⟩,w⟩
  rintro ⟨b,r,⟨i,h⟩,w⟩
  exact ⟨r,⟨i,fun v => ⟨b v,h v⟩⟩,w⟩

theorem even_all : AllWin (fun _ : Addr => 0) :=
  fun _ _ => (Reader.win_const 0 0 (fun _ _ => rfl)).mpr rfl

theorem first (p : S → Prop) : Recognized {t : Tree S | p (t [])} := by
  let A : Aut S Bool := ⟨true,fun _ => 0,fun b a l =>
    (b = true → p a) ∧ ∀ d, l d = false⟩
  refine ⟨Bool,inferInstance,A,funext fun t => propext ⟨?_,?_⟩⟩
  · rintro ⟨r,⟨e,h⟩,_⟩
    exact (h []).1 e
  intro h
  exact ⟨fun v => v.isEmpty,⟨rfl,by
    rintro (_|⟨d,v⟩)
    · exact ⟨fun _ => h, fun _ => rfl⟩
    exact ⟨fun b => by contradiction,fun _ => rfl⟩⟩,even_all⟩

theorem localRule [Finite S] (p : S → (Bool → S) → Prop) :
    Recognized {t : Tree S | ∀ v, p (t v) (children t v)} := by
  let A : Aut S (Option S) := ⟨none,fun _ => 0,fun b a l =>
    (b = none ∨ b = some a) ∧ ∃ f, p a f ∧ l = some ∘ f⟩
  refine ⟨_,inferInstance,A,funext fun t => propext ⟨?_,?_⟩⟩
  · rintro ⟨r,⟨_,h⟩,_⟩ v
    obtain ⟨f,m,e⟩ := (h v).2
    have eq : f = children t v := by
      funext d
      have c := (h (d::v)).1
      have g : r (d::v) = some (f d) := congrFun e d
      rw [g] at c
      exact Option.some.inj (c.resolve_left (by simp))
    exact eq ▸ m
  intro h
  let r : Tree (Option S) := fun v => if v = [] then none else some (t v)
  refine ⟨r,⟨rfl,fun v => ⟨?_,children t v,h v,funext fun d => by simp [r,children]⟩⟩,even_all⟩
  by_cases e : v = []
  · exact Or.inl (by simp [r,e])
  exact Or.inr (by simp [r,e])

theorem everywhere (p : S → Prop) : Recognized {t : Tree S | ∀ v, p (t v)} := by
  let A : Aut S Unit := ⟨(),fun _ => 0,fun _ a _ => p a⟩
  exact ⟨Unit,inferInstance,A,funext fun _ => propext
    ⟨fun ⟨_,h,_⟩ => h.2,fun h => ⟨fun _ => (),⟨rfl,h⟩,even_all⟩⟩⟩

theorem somewhere (p : S → Prop) : Recognized {t : Tree S | ∃ v, p (t v)} := by
  convert (everywhere (fun x => ¬p x)).compl using 1
  ext; simp

def One (x : Tree Bool) := ∃! v, x v = true
def flag (v : Addr) (u : Addr) : Bool := decide (u = v)
@[simp] theorem flag_iff (u v) : flag u v = true ↔ v = u := decide_eq_true_iff ..

theorem one_iff {x : Tree Bool} : One x ↔ ∃ v, x = flag v := by
  constructor
  · rintro ⟨v,e,h⟩
    exact ⟨v,funext fun w => Bool.eq_iff_iff.mpr
      ((show x w = true ↔ w = v from ⟨h w,fun g => g ▸ e⟩).trans (flag_iff ..).symm)⟩
  rintro ⟨v,rfl⟩
  exact ⟨v,by simp,fun w h => (flag_iff ..).mp h⟩

theorem one_regular : Recognized {x : Tree Bool | One x} := by
  have two := project ((somewhere (fun p : Bool × Bool => p.1 = true ∧ p.2 = true)).inter
    (somewhere (fun p : Bool × Bool => p.1 = true ∧ p.2 = false)))
  convert (somewhere (fun b : Bool => b = true)).inter two.compl using 1
  ext x
  constructor
  · rintro ⟨v,a,h⟩
    refine ⟨⟨v,a⟩,?_⟩
    rintro ⟨b,⟨i,m,c⟩,j,n,e⟩
    change b i = true at c
    change b j = false at e
    rw [h i m,← h j n,e] at c; contradiction
  rintro ⟨⟨v,a⟩,h⟩
  refine ⟨v,a,fun w b => by_contra fun e => h ⟨flag v,⟨v,a,by simp⟩,w,b,?_⟩⟩
  exact Bool.eq_false_iff.mpr (fun z => e ((flag_iff ..).mp z))

def ActiveSet (t x : Tree Bool) := ∀ v, x v = true → Live t v

theorem active_regular (node var : S → Bool) :
    Recognized {t : Tree S | ActiveSet (node ∘ t) (var ∘ t)} := by
  let A : Aut S Bool := ⟨true,fun _ => 0,fun p a l =>
    (var a = true → p = true) ∧ ∀ b, l b = (p && !(node a))⟩
  refine ⟨Bool,inferInstance,A,funext fun t => propext ⟨?_,?_⟩⟩
  · rintro ⟨r,⟨_,h⟩,_⟩
    have e (v) : r v = true → Live (node ∘ t) v := by
      induction v with
      | nil => exact fun _ => trivial
      | cons d v ih =>
        intro a
        have ea : r (d::v) = (r v && !(node (t v))) := (h v).2 d
        rw [ea] at a
        have g := Bool.and_eq_true_iff.mp a
        exact ⟨ih g.1,(Bool.not_eq_true' _).mp g.2⟩
    exact fun v a => e v ((h v).1 a)
  intro h
  classical
  let r := fun v => decide (Live (node ∘ t) v)
  refine ⟨r,⟨by exact decide_eq_true trivial,fun v => ⟨fun a => decide_eq_true (h v a),fun b => ?_⟩⟩,even_all⟩
  apply Bool.eq_iff_iff.mpr
  simp only [r,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true'];rfl

end MSO
end UPTA

