module
public import UPTA.Inclusion
public import UPTA.Branches

@[expose] public section
namespace UPTA
open Function Relation Set

open Parity

variable {S Q R I : Type}


theorem fork_regular (a : S) (s : Bool → Tree S) (r : ∀ i, Regular (s i)) :
    Regular (fork a s) := by
  refine ((finite_iUnion r).insert (fork a s)).subset ?_
  rintro _ ⟨v,rfl⟩
  induction v using List.reverseRecOn with
  | nil => exact Or.inl (cone_root _)
  | append_singleton u d _ =>
    exact Or.inr (mem_iUnion.mpr ⟨d,u,by rw [← subcone,fork_cone]⟩)

theorem periodic_range {w : ℕ → S} (p : Periodic w) : (range (shift w)).Finite := by
  obtain ⟨n,pos,per⟩ := p
  refine (finite_range (fun x : Fin n => shift w x.val)).subset ?_
  rintro _ ⟨i,rfl⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i < n
    · exact ⟨⟨i,lt⟩,rfl⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    have eq : shift w (n+m) = shift w m := by
      funext j
      unfold shift
      rw [Nat.add_assoc,Nat.add_comm n,per]
    rw [eq];exact ih _ (by omega)

theorem ray_regular {d : Bits} {a : ℕ → S} {s : ℕ → Tree S}
    (pd : Periodic d) (pa : Periodic a) (ps : Periodic s) (g : ∀ i, Regular (s i)) :
    Regular (ray d a s) := by
  have small : (range s).Finite := ((periodic_range ps).image (fun u => u 0)).subset
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,by simp [shift]⟩)
  have hs : (⋃ t ∈ range s, range (cone t)).Finite := small.biUnion (by
    rintro _ ⟨i,rfl⟩;exact g i)
  have hd := ((periodic_range pd).prod ((periodic_range pa).prod (periodic_range ps))).image
    (fun x => ray x.1 x.2.1 x.2.2)
  refine (hd.union hs).subset ?_
  rintro _ ⟨v,rfl⟩
  rcases locate d v with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · exact Or.inl ⟨(shift d i,shift a i,shift s i),⟨⟨i,rfl⟩,⟨i,rfl⟩,⟨i,rfl⟩⟩,
      (ray_cone ..).symm⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨s i,⟨i,rfl⟩,u,by rw [← subcone,ray_side]⟩)

theorem rank_fork (x : Bool → Tree Bool) {n} (h : ∀ b, RankLE (x b) n) :
    RankLE (fork false x) n := by
  apply eq_empty_of_forall_notMem
  intro d g
  have e := derive_cone 1 _ g
  rw [show nodes d 1 = [d 0] by rfl,fork_cone,show derive (B₀ (x (d 0))) n = ∅ from h _] at e
  exact e

theorem rank_ray (d : Bits) (s : ℕ → Tree Bool) {n} (h : ∀ i, RankLE (s i) n) :
    RankLE (ray d (fun _ => false) s) (n+1) := by
  let t := ray d (fun _ => false) s
  have only (e : Bits) (g : e ∈ derive (B₀ t) n) : e = d := by
    rcases split_branch d (nodes_branch e) with eq|⟨i,b⟩
    · exact funext fun j => prefix_bits (Nat.lt_succ_self j) (congrFun eq (j+1))
    have k := derive_cone (i+1) _ g
    rw [b,show cone t (side d i) = s i from ray_side ..,
      show derive (B₀ (s i)) n = ∅ from h _] at k
    exact k.elim
  apply eq_empty_of_forall_notMem
  intro e g
  obtain ⟨u,b,_,ne⟩ := g.2 0
  exact ne ((only u b).trans (only e g.1).symm)

theorem marked_good : Regular marked ∧ RankLE marked 0 :=
  ⟨(finite_singleton marked).subset (by rintro _ ⟨v,rfl⟩;exact rfl),
    eq_empty_of_forall_notMem (fun _ h => (by have : true = false := h 0; contradiction))⟩

def Pool (A : Aut Bool Q) (n : ℕ) : Set (Set Q) :=
  {x | ∃ t, Regular t ∧ RankLE t n ∧ prof A t = x}

theorem pool_chain (A : Aut Bool Q) (n) : Pool A n ⊆ Pool A (n+1) := by
  rintro _ ⟨t,r,h,e⟩
  exact ⟨t,r,rank_mono h (Nat.le_succ _),e⟩

theorem count_limit {X : Type} [Finite X] (D : ℕ → Set X) (ne : (D 0).Nonempty)
    (inc : ∀ i, D i ⊆ D (i+1)) : ∃ n, n ≤ Nat.card X - 1 ∧ D (n+1) ⊆ D n := by
  by_contra h
  have grows (n) (le : n ≤ Nat.card X) : n < (D n).ncard := by
    induction n with
    | zero => exact (ncard_pos (s := D 0)).mpr ne
    | succ i ih =>
      exact lt_of_le_of_lt (ih (by omega)) (ncard_lt_ncard ⟨inc i,fun e => h ⟨i,by omega,e⟩⟩)
  have cap := ncard_le_ncard (subset_univ (D (Nat.card X)))
  rw [ncard_univ] at cap
  exact Nat.not_lt_of_ge cap (grows _ le_rfl)

theorem pool_closed (A : Aut Bool Q) {n} (full : Pool A (n+1) ⊆ Pool A n) :
    Closed (parent A false) (periodicValue A) (Pool A n) := by
  constructor
  · rintro _ ⟨x,rx,hx,rfl⟩ _ ⟨y,ry,hy,rfl⟩
    let b := pair x y
    refine ⟨fork false b,fork_regular _ _ (by rintro (_|_);exact rx;exact ry),
      rank_fork _ (by rintro (_|_);exact hx;exact hy),?_⟩
    simpa only [fork_root,fork_cone] using! (parent_eq A (fork false b)).symm
  intro w per ok
  let L := Pool A n
  choose rep reg rk pr using fun x : ↥L => x.property
  let s := fun i => rep ⟨_,ok i⟩
  let d := Prod.fst ∘ w
  have ps : Periodic s := by
    obtain ⟨m,pos,e⟩ := per
    exact ⟨m,pos,fun i => congrArg rep (Subtype.ext (congrArg Prod.snd (e i)))⟩
  exact full ⟨_,ray_regular (per.map Prod.fst) (show Periodic (fun _ => false) from
    ⟨1,by decide,fun _ => rfl⟩) ps (fun _ => reg _),rank_ray d s (fun _ => rk _),
    (periodic_eq A w s (fun _ => pr _)).symm⟩

theorem erasure_exists [Finite Q] (A : Aut Bool Q) (un : Statewise A) :
    ∃ t, Regular t ∧ Thin t ∧ RankLE t (2^Nat.card Q - 1) ∧ prof A t ⊆ prof A zeroTree := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨n,le,full⟩ := count_limit (Pool A) ⟨_,marked,marked_good.1,marked_good.2,rfl⟩ (pool_chain A)
  have ne : (Pool A n).Nonempty :=
    ⟨_,marked,marked_good.1,rank_mono marked_good.2 (Nat.zero_le _),rfl⟩
  obtain ⟨P,sub,m⟩ := minimal_set (pool_closed A full) ne
  have inc := inclusion A un m (by
    intro p hp
    obtain ⟨t,_,_,e⟩ := sub hp
    exact ⟨t,e⟩)
  obtain ⟨p,hp⟩ := m.1
  obtain ⟨t,r,h,e⟩ := sub hp
  rw [← e] at hp
  exact ⟨t,r,thin_of_rank h,rank_mono h (by simpa [Nat.card_eq_fintype_card] using le),inc _ hp⟩

theorem separate [Finite Q] (A : Aut Bool Q) (u : UAut A) (z : ¬Lang A zeroTree) :
    ∃ t, Regular t ∧ Thin t ∧ RankLE t (2^Nat.card Q - 1) ∧ ¬Lang A t := by
  by_cases ne : ∃ t, Lang A t
  · obtain ⟨h,e,un⟩ := trimming u ne
    obtain ⟨t,r,c,b,i⟩ := erasure_exists _ un
    have le := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := Retained A))
    rw [← e] at z ⊢
    exact ⟨t,r,c,rank_mono b (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) _),
      fun l => z (lang_iff.mpr (i (lang_iff.mp l)))⟩
  exact ⟨marked,marked_good.1,thin_of_rank marked_good.2,
    rank_mono marked_good.2 (Nat.zero_le _),fun l => ne ⟨_,l⟩⟩

theorem no_separator [Finite Q] (A : Aut Bool Q) (u : UAut A)
    (c : ∀ t, Thin t → Lang A t) : Lang A zeroTree := by
  by_contra z
  obtain ⟨t,_,h,_,r⟩ := separate A u z
  exact r (c _ h)

end UPTA

