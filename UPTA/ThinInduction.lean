module
public import UPTA.Erasure

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def ConnectedBad (P : Addr → Prop) : Addr → Prop
  | [] => ¬P []
  | d::v => ConnectedBad P v ∧ ¬P (d::v)

theorem thin_induction {t : Tree Bool} (thin : Thin t) (P : Addr → Prop)
    (mark : ∀ v, t v = true → P v)
    (forked : ∀ v, t v = false → (∀ d, P (d::v)) → P v)
    (rayCase : ∀ v (d : Bits), (∀ n, t (nodes d n ++ v) = false) →
      (∀ n, P (side d n ++ v)) → P v) : P [] := by
  by_contra bad
  let T := {v | ConnectedBad P v}
  have fail (v) (h : v ∈ T) : ¬P v := by cases v;exact h;exact h.2
  have z (v) (h : v ∈ T) : t v = false := Bool.eq_false_iff.mpr (fun e => fail _ h (mark _ e))
  have pr : Pruned T := by
    refine ⟨⟨[],bad⟩,fun _ _ h => h.1,fun v h => ?_⟩
    by_contra none
    exact fail _ h (forked _ (z _ h) (fun d => by_contra fun no => none ⟨d,h,no⟩))
  apply splits pr _ (thin.mono (fun _ h i => z _ (h i)))
  rintro ⟨u,ch,h⟩
  choose d e using ch
  have eq (i) : nodes d i ++ u 0 = u i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [nodes,List.cons_append,ih,e]
  apply fail _ (h 0).1
  apply rayCase _ d
  · intro n;rw [eq];exact z _ (h n).1
  intro i
  rw [side,List.cons_append,eq]
  by_contra n
  have k := (h i).2 (!d i) ⟨(h i).1,n⟩
  have a := (List.cons.inj ((e i).symm.trans k)).1
  simp at a

theorem thin_cone {t : Tree Bool} (thin : Thin t) {v : Addr}
    (live : ∀ n ≤ v.length, t (v.drop n) = false) : Thin (cone t v) := by
  exact by
    have make (d : Bits) : ∃ e, nodes e v.length = v ∧ shift e v.length = d := by
      clear live
      induction v generalizing d with
      | nil => exact ⟨d,rfl,shift_zero _⟩
      | cons c v ih =>
        obtain ⟨w,e,s⟩ := ih (fun n => match n with | 0 => c | i+1 => d i)
        refine ⟨w,by rw [List.length_cons,nodes,show w v.length = c from congrFun s 0,e],?_⟩
        rw [List.length_cons,← shifted_twice,s]
        funext i; simp only [shift,Nat.add_comm 1 i]
    choose f g k using make
    have inj : Injective f := fun x y e => (k x).symm.trans ((congrArg (fun w => shift w v.length) e).trans (k y))
    refine (thin.preimage inj).mono ?_
    intro d h i
    change t (nodes (f d) i) = false
    rcases le_total i v.length with a|a
    · have aux (n : ℕ) : (nodes (f d) (i+n)).drop n = nodes (f d) i := by
        induction n with
        | zero => simp
        | succ n ih => rw [← Nat.add_assoc,nodes,List.drop_succ_cons];exact ih
      have z := aux (v.length-i)
      rw [Nat.add_sub_of_le a,g] at z
      rw [← z];exact live _ (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [nodes_add,g,k]
    exact h j

end UPTA

