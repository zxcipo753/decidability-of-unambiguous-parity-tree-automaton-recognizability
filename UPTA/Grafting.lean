module
public import Parity.Pump

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


abbrev Addr := List Bool
abbrev Tree (A : Type) := Addr → A
abbrev Aut (A Q : Type) := TreeAut Bool A Q

def cone (t : Tree S) (v : Addr) : Tree S := fun u => t (u ++ v)
@[simp] theorem cone_nil (t : Tree S) (v) : cone t v [] = t v := rfl
@[simp] theorem cone_root (t : Tree S) : cone t [] = t := by funext v; simp [cone]
@[simp] theorem subcone (t : Tree S) (v u) : cone (cone t v) u = cone t (u ++ v) := by
  funext w; simp [cone]

def Success (A : Aut S Q) (t : Tree S) (r : Tree Q) :=
  (∀ v, A.edge (r v) (t v) (fun d => r (d::v))) ∧ AllWin (A.color ∘ r)

def prof (A : Aut S Q) (t : Tree S) : Set Q :=
  {q | ∃ r, r [] = q ∧ Success A t r}

def UniqueAt (A : Aut S Q) (q : Q) :=
  ∀ ⦃t : Tree S⦄ ⦃r r' : Tree Q⦄, r [] = q → r' [] = q → Success A t r → Success A t r' → r = r'

def UAut (A : Aut S Q) := UniqueAt A A.start
def Statewise (A : Aut S Q) := ∀ q, UniqueAt A q

variable {A : Aut S Q} {t t' : Tree S} {r r' : Tree Q} {q : Q}

theorem lang_iff : Lang A t ↔ A.start ∈ prof A t :=
  ⟨fun ⟨u,⟨e,h⟩,w⟩ => ⟨u,e,h,w⟩,fun ⟨u,e,h,w⟩ => ⟨u,⟨e,h⟩,w⟩⟩

theorem Success.below (s : Success A t r) (v) : Success A (cone t v) (cone r v) := by
  refine ⟨fun u => s.1 (u ++ v),fun u br => chain_win s.2 (u := fun i => u i ++ v) ?_⟩
  intro i
  obtain ⟨d,e⟩ := br.2 i
  exact ⟨d,by simp only [e,List.cons_append]⟩

theorem Success.mem (s : Success A t r) (v) : r v ∈ prof A (cone t v) :=
  ⟨_,rfl,s.below v⟩

theorem tail_chain {u : ℕ → Addr} (ch : Chain u) (n : ℕ) :
    ∃ v : ℕ → Addr, Branch v ∧ ∀ i, u (n+i) = v i ++ u n := by
  choose d hd using ch
  refine ⟨_,nodes_branch (fun i => d (n+i)),?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,hd,ih,nodes,List.cons_append]

-- Two distinct holes have disjoint cones, including their roots.
structure Cut (I : Type) where
  atNode : I → Addr
  disjoint : ∀ {i j : I} {v w : Addr}, v ++ atNode i = w ++ atNode j → i = j

namespace Cut
variable (H : Cut I)

def Inside (v : Addr) := ∃ i u, u ++ H.atNode i = v

open Classical in
noncomputable def fill (t : Tree S) (b : I → Tree S) (v : Addr) : S :=
  if h : H.Inside v then b h.choose h.choose_spec.choose else t v

theorem outside (t : Tree S) (b : I → Tree S) {v} (h : ¬H.Inside v) :
    H.fill t b v = t v := dite_eq_right h

theorem inside (t : Tree S) (b : I → Tree S) (i : I) (u : Addr) :
    H.fill t b (u ++ H.atNode i) = b i u := by
  have h : H.Inside (u ++ H.atNode i) := ⟨i,u,rfl⟩
  rw [fill,dite_eq_left h]
  have uniq (j : I) (w : Addr) (e : w ++ H.atNode j = u ++ H.atNode i) : b j w = b i u := by
    have := H.disjoint e
    subst j
    rw [List.append_cancel_right e]
  exact uniq _ _ h.choose_spec.choose_spec

@[simp] theorem filled (t : Tree S) (b : I → Tree S) (i : I) :
    cone (H.fill t b) (H.atNode i) = b i := funext (H.inside t b i)

theorem ext {a b : Tree S} (out : ∀ v, ¬H.Inside v → a v = b v)
    (eq : ∀ i, cone a (H.atNode i) = cone b (H.atNode i)) : a = b := by
  funext v
  by_cases e : H.Inside v
  · obtain ⟨i,u,rfl⟩ := e
    exact congrFun (eq i) u
  exact out _ e

theorem atEntry (b : I → Tree Q) (start : ∀ i, b i [] = r (H.atNode i))
    {v} (h : ∀ i u, u ++ H.atNode i = v → u = []) :
    H.fill r b v = r v := by
  by_cases e : H.Inside v
  · obtain ⟨i,u,hu⟩ := e
    have := h _ _ hu
    subst u
    subst v
    rw [inside,start]
    rfl
  exact H.outside _ _ e

theorem graft (s : Success A t r) (outside : ∀ v, ¬H.Inside v → t' v = t v)
    (b : I → Tree Q) (start : ∀ i, b i [] = r (H.atNode i))
    (good : ∀ i, Success A (cone t' (H.atNode i)) (b i)) :
    H.fill r b [] = r [] ∧ Success A t' (H.fill r b) := by
  refine ⟨H.atEntry b start (by simp),?_,?_⟩
  · intro v
    by_cases e : H.Inside v
    · obtain ⟨i,u,rfl⟩ := e
      simp only [H.inside,← List.cons_append]
      exact (good i).1 u
    have child (d : Bool) : H.fill r b (d::v) = r (d::v) := by
      apply H.atEntry b start
      rintro i (_|⟨a,u⟩) h
      · rfl
      exact (e ⟨i,u,(List.cons.inj h).2⟩).elim
    simp only [H.outside _ _ e,outside _ e,child]
    exact s.1 v
  · intro u br
    by_cases hit : ∃ n, H.Inside (u n)
    · obtain ⟨n,i,v,hv⟩ := hit
      obtain ⟨w,c,eq⟩ := tail_chain br.2 n
      apply (wins_tail (q := fun j => A.color (b i (w j ++ v))) n ?_).mpr
      · apply chain_win (good i).2 (u := fun j => w j ++ v)
        intro j
        obtain ⟨d,e⟩ := c.2 j
        exact ⟨d,by simp only [e,List.cons_append]⟩
      intro j hj
      have e := eq (j-n)
      rw [Nat.add_sub_of_le hj,← hv,← List.append_assoc] at e
      simp only [comp_apply,e,inside]
    have eq (n) := H.outside r b (v := u n) (fun h => hit ⟨n,h⟩)
    simpa only [comp_apply,eq] using s.2 u br

theorem transfer (out : ∀ v, ¬H.Inside v → t' v = t v)
    (sub : ∀ i, prof A (cone t (H.atNode i)) ⊆ prof A (cone t' (H.atNode i))) :
    prof A t ⊆ prof A t' := by
  rintro _ ⟨r,rfl,s⟩
  choose b h g using (fun i => sub i (s.mem (H.atNode i)))
  exact ⟨_,H.graft s out b h g⟩

theorem grafting (out : ∀ v, ¬H.Inside v → t' v = t v)
    (same : ∀ i, prof A (cone t (H.atNode i)) = prof A (cone t' (H.atNode i))) :
    prof A t = prof A t' :=
  Subset.antisymm (H.transfer out (fun i => (same i).subset))
    (H.transfer (fun v e => (out v e).symm) (fun i => (same i).symm.subset))

end Cut

def single (v : Addr) : Cut Unit := ⟨fun _ => v,fun _ => rfl⟩

def Retained (A : Aut S Q) (q : Q) :=
  ∃ t r, r [] = A.start ∧ Success A t r ∧ ∃ v, r v = q

theorem insert_success (h : Retained A q) (ini : r [] = q) (g : Success A t r) :
    (∀ w, Retained A (r w)) ∧ (UAut A → UniqueAt A q) := by
  obtain ⟨t₀,r₀,start,s,v,rfl⟩ := h
  let H := single v
  have add {u : Tree S} {l : Tree Q} (i : l [] = r₀ v) (a : Success A u l) :
      H.fill r₀ (fun _ => l) [] = r₀ [] ∧
      Success A (H.fill t₀ (fun _ => u)) (H.fill r₀ (fun _ => l)) :=
    H.graft s (fun _ e => H.outside _ _ e) _ (fun _ => i) (fun j => by rw [Cut.filled]; exact a)
  constructor
  · intro w
    have y := add ini g
    exact ⟨_,_,y.1.trans start,y.2,w ++ H.atNode (),H.inside r₀ (fun _ => r) () w⟩
  intro uniq u l m il im sl sm
  have e := uniq ((add il sl).1.trans start) ((add im sm).1.trans start) (add il sl).2 (add im sm).2
  simpa only [Cut.filled] using congrArg (fun a => cone a (H.atNode ())) e

def trim (A : Aut S Q) (h : Retained A A.start) : Aut S (Subtype (Retained A)) where
  start := ⟨_,h⟩
  color q := A.color q
  edge q a f := A.edge q a (fun d => f d)

theorem trimming (u : UAut A) (ne : ∃ t, Lang A t) :
    ∃ h : Retained A A.start, Lang (trim A h) = Lang A ∧ Statewise (trim A h) := by
  obtain ⟨t,r,⟨e,a⟩,b⟩ := ne
  have h : Retained A A.start := ⟨t,r,e,⟨a,b⟩,[],e⟩
  refine ⟨h,funext fun s => propext ⟨?_,?_⟩,?_⟩
  · rintro ⟨l,⟨i,g⟩,w⟩
    exact ⟨fun v => (l v).val,⟨congrArg Subtype.val i,g⟩,w⟩
  · rintro ⟨l,⟨i,g⟩,w⟩
    exact ⟨fun v => ⟨l v,s,l,i,⟨g,w⟩,v,rfl⟩,⟨Subtype.ext i,g⟩,w⟩
  intro q s l m il im sl sm
  have eq := (insert_success q.property (r := fun v => (l v).val) (t := s)
    (congrArg Subtype.val il) sl).2 u (t := s) (r := fun v => (l v).val)
    (r' := fun v => (m v).val) (congrArg Subtype.val il) (congrArg Subtype.val im) sl sm
  exact funext fun v => Subtype.ext (congrFun eq v)

end UPTA

