module
public import UPTA.Records
public import UPTA.Subalgebra

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


namespace MSO

def UniqueFlags (A : Aut Flagged Q) (a : Record Q) (q : Q) :=
  ∀ t, Small t → record A t = a → ∃! v, Leaf t v ∧ q ∈ prof A (pointed t v)

variable {A : Aut Flagged Q}

theorem flags_down {x y : Record Q} {q : Q} {l : Bool → Q} {d : Bool}
    (g : UniqueFlags A (ctx (joinRecord A) (d,y) x) q) (side : y ∈ Available A)
    (row : A.edge q (false,false) l) (inside : l d ∈ x.2) (off : l (!d) ∈ y.1) :
    UniqueFlags A x (l d) := by
  intro t small eq
  rw [← eq] at inside
  obtain ⟨u,hu,eu⟩ := side
  let s := if d then pair u t else pair t u
  let r := fork false s
  have sm : Small r := by
    cases d
    · exact small_binary small hu
    exact small_binary hu small
  have er : record A r = ctx (joinRecord A) (d,y) x := by
    rw [← eq,← eu]
    cases d
    · exact record_binary A t u
    exact record_binary A u t
  have main : cone r [d] = t := by cases d <;> simp [r,s,pair]
  have other : cone r [!d] = u := by cases d <;> simp [r,s,pair]
  have opp : l (!d) ∈ prof A (blank (cone r [!d])) := by rw [other];rw [← eu] at off;exact off
  have up (v) (p : Leaf t v ∧ l d ∈ prof A (pointed t v)) :
      Leaf r (v ++ [d]) ∧ q ∈ prof A (pointed r (v ++ [d])) := by
    rw [← main] at p
    exact ⟨(leaf_down (fork_root ..) d v).mpr p.1,flag_row (fork_root ..) row p.2 opp⟩
  obtain ⟨v,h⟩ := inside
  exact ⟨v,h,fun w hw => List.append_cancel_right ((g r sm er).unique (up w hw) (up v h))⟩

theorem no_flag_choice [Finite Q] (A : Aut Flagged Q)
    (good : ∀ t, Small t → ∃! v, Leaf t v ∧ A.start ∈ prof A (pointed t v)) : False := by
  classical
  obtain ⟨P,sub,m⟩ := minimal_set (record_closed A)
    ⟨record A marked,marked,⟨0,marked_good.2⟩,rfl⟩
  let V := {v : ↥P × Q // UniqueFlags A v.1.val v.2}
  obtain ⟨a,ha⟩ := m.1
  have : Nonempty V := ⟨⟨(⟨a,ha⟩,A.start),fun t sm _ => good t sm⟩⟩
  let pi := fun v : V => v.val.1
  let state := fun v : V => v.val.2
  let f := restrictF m.2.1
  let D := fun (v : V) (c : Letter ↥P) (u : V) =>
    ctx f c (pi u) = pi v ∧ ∃ l : Bool → Q, A.edge (state v) (false,false) l ∧
      l c.1 = state u ∧ l (!c.1) ∈ c.2.val.1
  have cov : Covers f pi D := by
    intro v x y e
    have g : UniqueFlags A (f x y).val (state v) := by rw [e];exact v.property
    obtain ⟨t,sm,et⟩ := sub (f x y).property
    have mem : state v ∈ (joinRecord A x.val y.val).2 := by
      change state v ∈ (f x y).val.2
      rw [← et]
      exact (g _ sm et).exists
    obtain ⟨d,l,row,inside,off⟩ := mem
    cases d with
    | false =>
      let u : V := ⟨(x,l false),flags_down (x := x.val) g (sub y.property) row inside off⟩
      exact Or.inl ⟨u,⟨e,l,row,rfl,off⟩,rfl⟩
    | true =>
      let u : V := ⟨(y,l true),flags_down (x := y.val) g (sub x.property) row inside off⟩
      exact Or.inr ⟨u,⟨e,l,row,rfl,off⟩,rfl⟩
  have rot := restrict_rotate m.2.1 (fun w _ h => record_rotate A w (fun i => sub (h i)))
  obtain ⟨w,u,per,path,pr⟩ := spine rot (restrict_simple m) cov (fun _ _ _ g => g.1)
  let d : Bits := fun i => (w i).1
  let s := fun i => rep A (w i).2.val
  let r := ray d (fun _ => false) s
  let t := fun i => cone r (nodes d i)
  have et (i) : t i = recordTree A (raw (shift w i)) := ray_cone d (fun _ => false) s i
  have sym (i) : record A (t i) = (pi (u i)).val := by
    rw [pr,restrict_eq _ (per.shifted i),et];rfl
  have sm (i) : Small (t i) := by rw [et];exact record_small ..
  have pick (i) : ∃! v, Leaf (t i) v ∧ state (u i) ∈ prof A (pointed (t i) v) :=
    (u i).property (t i) (sm i) (sym i)
  choose leaf h uniq using pick
  obtain ⟨i,_,low⟩ := smallest (fun _ : ℕ => True) ⟨0,trivial⟩ (fun j => (leaf j).length)
  have z : t i [] = false := by unfold t;rw [cone_nil];exact ray_node ..
  have main : cone (t i) [d i] = t (i+1) := subcone ..
  have other : cone (t i) [!d i] = s i := by
    unfold t
    rw [subcone]
    exact ray_side d (fun _ => false) s i
  obtain ⟨l,row,next,off⟩ := (path i).2
  have opp : l (!d i) ∈ prof A (blank (cone (t i) [!d i])) := by
    rw [other]
    change l (!d i) ∈ (record A (s i)).1
    rw [(rep_ok A _ (sub (w i).2.property)).2];exact off
  have g := h (i+1)
  rw [← main] at g
  have eq := uniq i _ ⟨(leaf_down z (d i) _).mpr g.1,
    flag_row z row (d := d i) (by rw [show l (d i) = _ from next];exact g.2) opp⟩
  have b := low (i+1) trivial
  rw [← eq,List.length_append] at b
  simp at b

theorem choice (p : Formula 1) : ¬Chooses p := by
  intro h
  obtain ⟨Q,f,A,e⟩ := flagged_formula p
  apply no_flag_choice A
  rintro t ⟨_,sm⟩
  simpa only [← lang_iff,e] using h t (thin_of_rank sm)

end MSO
end UPTA
