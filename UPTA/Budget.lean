module
public import UPTA.SearchStates

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Budget

variable {k : ℕ} {t : Tree Bool}

theorem free_ok (t : Tree Bool) : Holds (free k) t :=
  fun _ _ => Nat.zero_le _

theorem policy_spec {p : State k} (h : Holds p t) :
    row p (t []) (policy t p) ∧ ∀ d, Holds (policy t p d) (cone t [d]) := by
  rcases p with ⟨(_|_),j⟩
  · change Avoid t j.val at h
    refine ⟨⟨?_,rfl⟩,?_⟩
    · by_cases e : t [] = true
      · exact Or.inr (Nat.eq_zero_of_le_zero (h [] e))
      exact Or.inl (Bool.eq_false_iff.mpr e)
    rintro (_|_)
    · intro v e
      simpa only [end_left] using! h (v ++ [false]) e
    intro v e
    have a := h (v ++ [true]) e
    rw [end_right] at a
    change j.val-1 ≤ rights v
    omega
  change Has t j.val at h
  rw [has_eq] at h
  unfold policy
  rw [ite_eq_left (by rfl : (true,j).1 = true)]
  by_cases e : t [] = true
  · rw [ite_eq_left e,e]
    exact ⟨rfl,fun d => free_ok _⟩
  have zero := Bool.eq_false_iff.mpr e
  rw [ite_eq_right e,zero]
  by_cases a : Avoid (cone t [true]) j.val
  · rw [ite_eq_left (show Avoid _ (true,j).2.val from a)]
    refine ⟨Or.inl rfl,?_⟩
    rintro (_|_)
    · exact (h.resolve_left e).resolve_right (not_not.mpr a)
    exact a
  rw [ite_eq_right (show ¬Avoid _ (true,j).2.val from a)]
  unfold Avoid at a
  push Not at a
  obtain ⟨w,m,b⟩ := a
  refine ⟨Or.inr ⟨Nat.zero_lt_of_lt b,rfl⟩,?_⟩
  rintro (_|_)
  · exact free_ok _
  exact ⟨w,m,show rights w ≤ j.val - 1 by omega⟩

theorem policy_win {r : Tree (State k)} (h : ∀ v, Holds (r v) (cone t v))
    (e : ∀ v, children r v = policy (cone t v) (r v)) :
    AllWin ((aut k).color ∘ r) := by
  intro u br
  choose d step using br.2
  have next (i) : r (u (i+1)) = policy (cone t (u i)) (r (u i)) (d i) := by
    rw [step]; exact congrFun (e _) _
  by_cases stop : ∃ i, (r (u i)).1 = false
  · obtain ⟨i,hi⟩ := stop
    have tail (n) (le : i ≤ n) : (r (u n)).1 = false := by
      induction le with
      | refl => exact hi
      | @step j _ ih =>
        rw [next,policy,ih]
        cases d j <;> rfl
    exact (Reader.win_const 0 i (fun j le => by simp [aut,tail j le])).mpr rfl
  have ongoing (i) : (r (u i)).1 = true := Bool.eq_true_of_not_eq_false (fun a => stop ⟨i,a⟩)
  let j := fun i => (r (u i)).2.val
  obtain ⟨i,_,lo⟩ := smallest (fun _ : ℕ => True) ⟨0,trivial⟩ j
  have forced_left (n) (eq : j n = j i) : t (u n) = false ∧
      Avoid (cone t (true :: u n)) (j i) ∧ d n = false ∧ j (n+1) = j i := by
    have act := ongoing (n+1)
    have min := lo (n+1) trivial
    have rstep := next n
    unfold policy at rstep
    rw [ite_eq_left (ongoing n)] at rstep
    split at rstep
    · rw [rstep] at act; contradiction
    rename_i zero
    split at rstep
    · rename_i a
      cases z : d n
      · rw [z] at rstep
        rw [← eq]
        rw [subcone] at a
        exact ⟨Bool.eq_false_iff.mpr zero,a,rfl,by unfold j;rw [rstep];rfl⟩
      rw [z] at rstep; rw [rstep] at act; contradiction
    rename_i na
    cases z : d n
    · rw [z] at rstep;rw [rstep] at act;contradiction
    rw [z] at rstep
    have pos : 0 < j n := by
      by_contra! le
      exact na (fun _ _ => le.trans (Nat.zero_le _))
    have down : j (n+1) = j n - 1 := by unfold j;rw [rstep];rfl
    omega
  have has : Has (cone t (u i)) (j i) := by
    have v := h (u i)
    rw [Holds,ite_eq_left (ongoing _)] at v
    exact v
  obtain ⟨w,m,b⟩ := has
  have impossible (w : Addr) (n) (e : j n = j i)
      (m : t (w ++ u n) = true) (b : rights w ≤ j i) : False := by
    induction w using List.reverseRecOn generalizing n with
    | nil => exact Bool.false_ne_true ((forced_left n e).1.symm.trans m)
    | append_singleton w c ih =>
      obtain ⟨_,a,l,ne⟩ := forced_left n e
      rw [List.append_assoc,List.singleton_append] at m
      cases c
      · rw [end_left] at b
        exact ih _ ne (by rw [step,l];exact m) b
      rw [end_right] at b
      have := a w m
      omega
  exact (impossible w i rfl m b).elim

theorem recognition (k) (t : Tree Bool) : Lang (aut k) t ↔ Has t k := by
  constructor
  · rintro ⟨r,⟨i,e⟩,w⟩
    have a := sound (t := t) (r := r) ⟨e,w⟩ []
    rw [i,cone_root] at a
    exact a
  intro a
  let r := descend (aut k).start (fun v p => policy (cone t v) p)
  have h (v) : Holds (r v) (cone t v) := by
    induction v with
    | nil => rw [cone_root];exact a
    | cons d v ih =>
      have g := (policy_spec ih).2 d
      rw [subcone] at g;exact g
  exact ⟨r,⟨rfl,fun v => (policy_spec (h v)).1⟩,policy_win h (fun _ => rfl)⟩

theorem budget (k : ℕ) :
    Fintype.card (State k) = 2*k+2 ∧ UAut (aut k) ∧
    (∀ t, Lang (aut k) t ↔ Has t k) ∧ ¬Lang (aut k) zeroTree ∧
    (∀ t, ¬Lang (aut k) t → (derive (B₀ t) k).Nonempty) ∧
    ∃ t, Regular t ∧ ¬Lang (aut k) t ∧ (derive (B₀ t) k).Nonempty ∧ RankLE t (k+1) := by
  refine ⟨by simp [State,Level,Nat.mul_add],unambiguous k _,recognition k,?_,
    fun t h => lower _ _ (mt (recognition k t).mpr h),hard k,hard_regular k,
    mt (recognition ..).mp (hard_reject k),lower _ _ (hard_reject k),?_⟩
  · rw [recognition]
    rintro ⟨_,e,_⟩;contradiction
  rw [RankLE,hard_zero]; exact F_upper _

end Budget
end UPTA

