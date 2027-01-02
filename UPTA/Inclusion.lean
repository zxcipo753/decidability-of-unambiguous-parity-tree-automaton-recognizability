module
public import UPTA.Membership
public import UPTA.Tracks
public import UPTA.Subalgebra

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


def zeroTree : Tree Bool := fun _ => false
def marked : Tree Bool := fun _ => true
def zeros : Scene Bool Unit := ⟨(),fun _ _ => (),fun _ b => b = false⟩
def periodicValue (A : Aut Bool Q) (w : ℕ → Letter (Set Q)) : Set Q :=
  {q | Track A (Prod.fst ∘ w) (fun _ => false) (Prod.snd ∘ w) q}

def SimpleProfile (A : Aut Bool Q) (P : Set (Set Q)) :=
  MinimalSet (parent A false) (periodicValue A) P

theorem periodic_eq (A : Aut Bool Q) (w : ℕ → Letter (Set Q)) (s : ℕ → Tree Bool)
    (r : ∀ i, prof A (s i) = (w i).2) :
    periodicValue A w = prof A (ray (Prod.fst ∘ w) (fun _ => false) s) := by
  ext q
  rw [ray_track,show prof A ∘ s = Prod.snd ∘ w from funext r]
  rfl

theorem parent_direction (A : Aut S Q) (t : Tree S) (d : Bool) :
    prof A t = ctx (parent A (t [])) (d,prof A (cone t [!d])) (prof A (cone t [d])) := by
  rw [← parent_eq A t];cases d <;> rfl

theorem profile_rotation (A : Aut Bool Q) {P : Set (Set Q)}
    (m : SimpleProfile A P) (real : ∀ p ∈ P, ∃ t, prof A t = p) :
    Rotates (restrictF m.2.1) (restrictV m.2.1) := by
  apply restrict_rotate
  intro w _ h
  choose s eq using fun i => real _ (h i)
  rw [periodic_eq A _ s eq,periodic_eq A (shift w 1) (shift s 1) (fun i => eq (1+i))]
  let d := Prod.fst ∘ w
  let t := ray d (fun _ => false) s
  have si : cone t [!d 0] = s 0 := ray_side _ _ _ 0
  have co := ray_cone d (fun _ => false) s 1
  have ro : t [] = false := ray_node _ _ _ 0
  have e := parent_direction A t (d 0)
  rw [si,eq,ro,show [d 0] = nodes d 1 from rfl,co] at e
  exact e

theorem inclusion [Finite Q] (A : Aut Bool Q) (un : Statewise A)
    {P : Set (Set Q)} (m : SimpleProfile A P) (real : ∀ p ∈ P, ∃ t, prof A t = p) :
    ∀ p ∈ P, p ⊆ prof A zeroTree := by
  classical
  let := Fintype.ofFinite Q
  rintro p hp q hq
  by_contra bad
  obtain ⟨k,b⟩ := Effective.finite_ceiling A.color
  have no : ¬FiniteForce (arena A zeros) true (zeros.start,q) := by
    intro f
    obtain ⟨t,fit,mem⟩ := (match_iff ..).mp f
    have e : t = zeroTree := funext fit
    exact bad (e ▸ mem)
  obtain ⟨B,fb,z₀,e₀⟩ := (finite_contest_determined
    (arena_bound (A := A) (fun x => Nat.lt_succ_of_le (b x)) zeros) _).resolve_left no
  let V := {v : ↥P × B.Z // (B.atPos v.2).2 ∈ v.1.val}
  have : Nonempty V := ⟨⟨⟨p,hp⟩,z₀⟩,by simp only [e₀];exact hq⟩
  let pi := fun v : V => v.val.1
  let state := fun v : V => (B.atPos v.val.2).2
  let f := restrictF m.2.1
  let D := fun (v : V) (c : Letter ↥P) (u : V) =>
    ctx f c (pi u) = pi v ∧ ∃ l : Bool → Q, A.edge (state v) false l ∧
      l c.1 = state u ∧ l (!c.1) ∈ c.2.val ∧
      B.edge v.val.2 (state v,false,l) c.1 u.val.2
  have cov : Covers f pi D := by
    intro v x y e
    have mem : state v ∈ parent A false x.val y.val := by
      change state v ∈ (f x y).val
      rw [e];exact v.property
    obtain ⟨l,row,ok⟩ := mem
    obtain ⟨d,r⟩ := B.act v.val.2 (state v,false,l) ⟨rfl,rfl,row⟩
    rcases r with stop|⟨_,z,path,next⟩
    · contradiction
    have eq : (B.atPos z).2 = l d := congrArg Prod.snd next
    cases d with
    | false =>
      left
      let u : V := ⟨(x,z),eq.symm ▸ (show l false ∈ x.val from ok false)⟩
      exact ⟨u,⟨e,l,row,eq.symm,ok true,path⟩,rfl⟩
    | true =>
      right
      let u : V := ⟨(y,z),eq.symm ▸ (show l true ∈ y.val from ok true)⟩
      exact ⟨u,⟨e,l,row,eq.symm,ok false,path⟩,rfl⟩
  obtain ⟨w,u,per,path,pr⟩ := spine (profile_rotation A m real) (restrict_simple m)
    cov (fun _ _ _ e => e.1)
  choose l row next opp play using fun i => (path i).2
  choose s hs using fun i => real _ (w i).2.property
  let d : Bits := fun i => (w i).1
  let t := ray d (fun _ => false) s
  have sym (i) : prof A (cone t (nodes d i)) = (pi (u i)).val := by
    rw [pr,restrict_eq _ (per.shifted i),periodic_eq A (raw (shift w i)) (shift s i) (fun j => hs (i+j))]
    exact congrArg (prof A) (ray_cone d (fun _ => false) s i)
  have mem : state (u 0) ∈ prof A t := by
    have e := sym 0
    rw [nodes,cone_root] at e
    rw [e]; exact (u 0).property
  obtain ⟨r,ini,good⟩ := mem
  have forced (i) : r (nodes d i) = state (u i) := by
    induction i with
    | zero => exact ini
    | succ i ih =>
      let v := nodes d i
      have e : A.edge (cone r v []) (cone t v []) (l i) := by
        rw [cone_nil,cone_nil,show r v = _ from ih,show t v = false from ray_node ..]
        exact row _
      have available (c : Bool) : l i c ∈ prof A (cone (cone t v) [c]) := by
        rw [subcone]
        by_cases same : c = d i
        · subst c
          change l i (w i).1 ∈ prof A (cone t (nodes d (i+1)))
          rw [sym,next];exact (u _).property
        have ne : c = !d i := by cases c <;> cases k : d i <;> simp_all
        rw [ne,show [!d i] ++ v = side d i by rfl,show cone t (side d i) = s i from ray_side ..,hs]
        exact opp _
      exact (unique_row un (good.below v) e available (d i)).trans (next i)
  have lose := B.forever (fun i => (u i).val.2) (fun i => (state (u i),false,l i)) d play
  have win := good.2 _ (nodes_branch d)
  simp only [comp_apply,forced] at win
  exact Bool.false_ne_true (lose.mp win)

end UPTA

