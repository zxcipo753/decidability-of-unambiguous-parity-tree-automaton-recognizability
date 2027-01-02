module
public import UPTA.Evaluation
public import UPTA.SquareTests

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace Square
variable {k : ℕ} [NeZero k] {t : Tree Bool} {d : Bits}

theorem good_mark (m : t [] = true) : Good t k := by
  refine ⟨diagonal 0,⟨fun _ => diagonal 0,?_,rfl⟩,?_⟩
  · intro v h
    induction v using List.reverseRecOn with
    | nil => exact ⟨fun _ => rfl,fun a => by rw [cone_nil,m] at a;contradiction⟩
    | append_singleton v d _ =>
      have a : t [] = false := ((live_append ..).mp h).1.2
      rw [m] at a;contradiction
  rintro p ⟨r,h,rfl⟩
  exact h.root.1 m

theorem fork_eval {p : Bool → Point k} (z : t [] = false)
    (side : ∀ i, Evaluates (cone t [i]) (p i)) : Evaluates t (op (p false) (p true)) := by
  choose r g e using side
  let y := op (p false) (p true)
  have c : Copy (fork y r) := by
    have a (b) : fork y r [b] = p b := (congrFun (fork_cone y r b) []).trans (e b)
    rw [Copy,a,a];rfl
  exact ⟨fork y r,fork_valid z c (fun b => by rw [fork_cone];exact g b),rfl⟩

theorem good_fork (z : t [] = false)
    (s : ∀ i, Good (cone t [i]) k) : Good t k := by
  choose p h u using s
  refine ⟨_,fork_eval z h,?_⟩
  rintro _ ⟨r,g,rfl⟩
  have eq (i) : r [i] = p i := u i _ ⟨_,g.below (v := [i]) ⟨trivial,z⟩,rfl⟩
  rw [show r [] = op (r [false]) (r [true]) from (g.root.2 z).1,eq,eq]

theorem ray_eval {p : ℕ → Point k} (z : d ∈ B₀ t)
    (h : ∀ i, Evaluates (cone t (side d i)) (p i)) :
    Evaluates t (value (fun i => (d i,p i))) := by
  choose r g e using h
  let w : StreamOf k := fun i => (d i,p i)
  let a := fun i => value (shift w i)
  let x := ray d a r
  have eq : stream d x = w := funext fun i =>
    Prod.ext rfl ((congrFun (ray_side d a r i) []).trans (e i))
  refine ⟨x,ray_valid z (fun i => by rw [show cone x _ = _ from ray_side d a r i];exact g i)
    (fun i => by rw [eq];exact ray_node d a r i),?_⟩
  exact (ray_node d a r 0).trans (congrArg value (shift_zero w))

theorem good_ray (z : d ∈ B₀ t)
    (s : ∀ i, Good (cone t (side d i)) k) : Good t k := by
  choose p h u using s
  refine ⟨_,ray_eval z h,?_⟩
  rintro _ ⟨r,g,rfl⟩
  rw [ray_forced g z]
  exact congrArg value (funext fun i => Prod.ext rfl (u i _ ⟨_,g.below (live_side z i),rfl⟩))

theorem total (a : Thin t) : Good t k := by
  have h : Good (cone t []) k := by
    refine thin_induction a (fun v => Good (cone t v) k) (fun _ h => good_mark h)
      (fun v z g => good_fork z ?_) (fun v d z g => good_ray (d := d) z ?_)
    · intro i;rw [subcone];exact g _
    intro i;rw [subcone];exact g _
  rwa [cone_root] at h

theorem least_recurrent (z : ℕ → Fin k) :
    ∃ c : Fin k, recurrent z c.val ∧ (∀ i, recurrent z i → c.val ≤ i) ∧ chooseDigit z = inc c := by
  classical
  obtain ⟨i,_,h⟩ := bounded_peak (fun j => (z j).val) (n := k) (fun j => (z j).isLt.le)
  have ex : ∃ c, recurrent z c := ⟨i,h⟩
  obtain ⟨j,_,e⟩ := Nat.find_spec ex 0
  refine ⟨⟨Nat.find ex,by rw [← e];exact (z j).isLt⟩,Nat.find_spec ex,
    fun _ a => Nat.find_min' ex a,?_⟩
  rw [chooseDigit,dite_eq_left ex]

theorem active_unique (thin : Thin t) {r s : Tree (Point k)} (a : Valid t r) (b : Valid t s)
    (v) (l : Live t v) : r v = s v := by
  cases z : t v with
  | true => exact ((a.below l).root.1 z).trans ((b.below l).root.1 z).symm
  | false =>
    have past (w) (hw : Live t w) (zw : t w = false) : ∀ n ≤ w.length, t (w.drop n) = false := by
      induction w with
      | nil => simp [zw]
      | cons d w ih =>
        rintro (_|n) h
        · exact zw
        exact ih hw.1 hw.2 n (Nat.le_of_succ_le_succ h)
    exact (total (k := k) (thin_cone thin (past v l z))).unique
      ⟨_,a.below l,rfl⟩ ⟨_,b.below l,rfl⟩

theorem copy_digit {r : Tree (Point k)} (a : Valid t r) (b : Bool) (z : alt b ∈ B₀ t) :
    let digits := fun i => r (nodes (alt b) i) (!(alt b i))
    ∃ c : Fin k, recurrent digits c.val ∧ (∀ i, recurrent digits i → c.val ≤ i) ∧ r [] b = inc c := by
  intro digits
  have e : digits = fun i => r (side (alt b) i) (alt b i) := by
    funext i
    have h := ((a.below (live_nodes z i)).root.2 (z i)).1.atDir (!(alt b i))
    rw [Bool.not_not] at h
    exact h
  obtain ⟨c,m,low,h⟩ := least_recurrent digits
  exact ⟨c,m,low,((a.root.2 (z 0)).2 b z).trans (by rw [← e]; exact h)⟩

theorem spine_eval (w : StreamOf k) (b : ℕ → Tree Bool)
    (e : ∀ i, Evaluates (b i) (w i).2) :
    Evaluates (ray (Prod.fst ∘ w) (fun _ => false) b) (value w) := by
  exact ray_eval (p := Prod.snd ∘ w) (d := Prod.fst ∘ w) (fun i => ray_node _ _ _ _)
    (fun i => by rw [ray_side];exact e _)

theorem regular_values (x : Point k) : ∃ t, Regular t ∧ Thin t ∧ Evaluates t x := by
  classical
  let T : Set (Point k) := {p | ∃ t n, Regular t ∧ RankLE t n ∧ Evaluates t p}
  have start : T.Nonempty := by
    obtain ⟨p,h,_⟩ := good_mark (k := k) (t := marked) rfl
    exact ⟨p,marked,0,marked_good.1,marked_good.2,h⟩
  have cl : Closed op value T := by
    constructor
    · rintro u ⟨a,m,ra,ba,ea⟩ v ⟨b,n,rb,bb,eb⟩
      let t := pair a b
      refine ⟨fork false t,max m n,fork_regular _ _ ?_,rank_fork _ ?_,
        fork_eval (p := pair u v) rfl ?_⟩
      · rintro (_|_);exact ra;exact rb
      · rintro (_|_);exact rank_mono ba (le_max_left ..);exact rank_mono bb (le_max_right ..)
      intro d; rw [fork_cone];cases d;exact ea;exact eb
    intro w p s
    choose b n g h q using fun x : ↥T => x.property
    let v := fun i => (⟨_,s i⟩ : ↥T)
    have per : Periodic (b ∘ v) := by
      obtain ⟨m,pos,a⟩ := p
      exact ⟨m,pos,fun i => congrArg b (Subtype.ext (congrArg Prod.snd (a i)))⟩
    obtain ⟨l,le⟩ := Effective.finite_ceiling n
    exact ⟨_,l+1,ray_regular (p.map Prod.fst)
      (show Periodic (fun _ => false) from ⟨1,Nat.zero_lt_one,fun _ => rfl⟩) per (fun _ => g _),
      rank_ray _ _ (fun _ => rank_mono (h _) (le _)),spine_eval w _ (fun i => q (v i))⟩
  obtain ⟨t,n,g,h,e⟩ := simple T cl start x
  exact ⟨t,g,thin_of_rank h,e⟩

theorem periodic_realization (w : StreamOf k) (p : Periodic w) :
    ∃ b : ℕ → Tree Bool, (∀ i, Evaluates (b i) (w i).2) ∧
      let t := ray (Prod.fst ∘ w) (fun _ => false) b
      Regular t ∧ Thin t ∧ Evaluates t (value w) := by
  classical
  choose b g h e using regular_values (k := k)
  let u := fun i => b (w i).2
  have per : Periodic u := p.map (fun c => b c.2)
  refine ⟨u,fun i => e _,ray_regular (p.map Prod.fst)
    ⟨1,Nat.zero_lt_one,fun _ => rfl⟩ per (fun _ => g _),?_,spine_eval w _ (fun _ => e _)⟩
  let d := Prod.fst ∘ w
  let t := ray d (fun _ => false) u
  have small (i) : {a : Bits | a ∈ B₀ t ∧ nodes a (i+1) = side d i}.Countable := by
    let f := fun a : Bits => shift a (i+1)
    have inj : InjOn f {a : Bits | a ∈ B₀ t ∧ nodes a (i+1) = side d i} :=
      fun _ ha _ hb eq => by_contra fun ne => tail_ne (ha.2.trans hb.2.symm) ne eq
    apply countable_of_injective_of_countable_image inj
    apply (h (w i).2).mono
    rintro _ ⟨a,⟨z,m⟩,rfl⟩
    have e := derive_cone (d := a) (t := t) (i+1) 0 z
    rw [m,show cone t _ = u i from ray_side d _ u i] at e
    exact e
  refine ((countable_iUnion small).insert d).mono ?_
  intro a z
  rcases split_branch d (nodes_branch a) with eq|⟨i,l⟩
  · exact Or.inl (funext fun i => prefix_bits (Nat.lt_succ_self i) (congrFun eq (i+1)))
  exact Or.inr (mem_iUnion.mpr ⟨i,z,l⟩)

theorem square (k : ℕ) (hk : 2 ≤ k) :
    letI : NeZero k := ⟨by omega⟩
    Nat.card (Point k) = k^2 ∧ Nonempty (Point k) ∧ Simple (op (k := k)) value ∧
    Rotates (op (k := k)) value ∧ (∀ p : Point k, ∃ x y, op x y = p) ∧
    Action (Contexts (op (k := k))) ∧ Powers (op (k := k)) ∧ Extensions (op (k := k)) ∧
    Exits (op (k := k)) ∧ ¬Coverage (Contexts (op (k := k))) ∧
    (∀ t, Thin t → Good t k) ∧ (∀ x : Point k, ∃ t, Regular t ∧ Thin t ∧ Evaluates t x) ∧
    ∀ w : StreamOf k, Periodic w → ∃ b : ℕ → Tree Bool, (∀ i, Evaluates (b i) (w i).2) ∧
      let t := ray (Prod.fst ∘ w) (fun _ => false) b
      Regular t ∧ Thin t ∧ Evaluates t (value w) := by
  let : NeZero k := ⟨by omega⟩
  exact ⟨by simp [Point],inferInstance,simple,rotation,onto,context_action rotation,
    powers hk,extensions hk,exits hk,no_coverage hk,fun _ => total,regular_values,periodic_realization⟩

end Square
end UPTA

