module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation

@[expose] public section
namespace UPTA
open Function Relation Set

theorem smallest {Y : Type} (p : Y → Prop) (h : ∃ x, p x) (r : Y → ℕ) :
    ∃ x, p x ∧ ∀ y, p y → r x ≤ r y := by
  classical
  have e : ∃ n, ∃ x, p x ∧ r x = n := ⟨_, h.choose, h.choose_spec, rfl⟩
  obtain ⟨x,hx,hr⟩ := Nat.find_spec e
  exact ⟨x,hx,fun y hy => hr.symm ▸ Nat.find_min' e ⟨y,hy,rfl⟩⟩

variable {X : Type}

structure Action (M : Set (X → X)) : Prop where
  unit : id ∈ M
  mul : ∀ {g h}, g ∈ M → h ∈ M → g ∘ h ∈ M
  fixed : ∀ {g}, g ∈ M → ∃ x, g x = x

def Arrow (M : Set (X → X)) (a z x y : X) :=
  ∃ f ∈ M, f a = x ∧ f z = y

abbrev Reach (R : X → X → Prop) := ReflTransGen R

variable {M : Set (X → X)} {a z x y : X}

theorem preserve (A : Action M) {g : X → X} (hg : g ∈ M)
    (p : Reach (Arrow M a z) x y) : Reach (Arrow M a z) (g x) (g y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨f,hf,rfl,rfl⟩ := h
    exact ih.tail ⟨_,A.mul hg hf,rfl,rfl⟩

-- Each fixed pair (x,g) can be encoded by g after a transporter to x.
-- If all maps fix a point, choosing one would exhaust the finite codomain,
-- leaving no encoding for the other fixed points of the identity.
theorem jordan [Finite X] (A : Action M) (a : X)
    (onto : ∀ x, ∃ g ∈ M, g a = x ∧ Surjective g) (z : X) (ne : z ≠ a) : False := by
  choose t ht using onto
  let F := {p : X × ↥M // p.2.val p.1 = p.1}
  let enc : F → ↥M := fun p => ⟨_, A.mul p.val.2.property (ht p.val.1).1⟩
  have inj : Injective enc := by
    rintro ⟨⟨x,g⟩,hx⟩ ⟨⟨y,h⟩,hy⟩ he
    have e : g.val ∘ t x = h.val ∘ t y := congrArg Subtype.val he
    have p := congrFun e a
    change g.val x = x at hx
    change h.val y = y at hy
    simp only [comp_apply,(ht x).2.1,(ht y).2.1,hx,hy] at p
    subst y
    have q : g = h := Subtype.ext (funext fun i => by
      obtain ⟨j,rfl⟩ := (ht x).2.2 i
      exact congrFun e j)
    subst h
    rfl
  choose f hf using (fun g : ↥M => A.fixed g.property)
  let pick : ↥M → F := fun g => ⟨(f g,g),hf g⟩
  have full : Surjective (enc ∘ pick) := Finite.surjective_of_injective
    (inj.comp fun _ _ h => congrArg (fun p : F => p.val.2) h)
  have same (b : X) : f ⟨id,A.unit⟩ = b := by
    obtain ⟨g,e⟩ := full (enc ⟨(b,⟨id,A.unit⟩),rfl⟩)
    have eq : (f g,g) = (b,(⟨id,A.unit⟩ : ↥M)) := congrArg Subtype.val (inj e)
    exact (congrArg f (congrArg Prod.snd eq)).symm.trans (congrArg Prod.fst eq)
  exact ne ((same z).symm.trans (same a))

def Stable (M : Set (X → X)) (s : Setoid X) :=
  ∀ f ∈ M, ∀ x y, s x y → s (f x) (f y)

def Primitive (M : Set (X → X)) :=
  ∀ s : Setoid X, Stable M s → ∀ u v, u ≠ v → s u v → ∀ x y, s x y

theorem changes {R : X → X → Prop} {p q : X} (h : Reach R p q)
    (k : X → X) (e : k p ≠ k q) :
    ∃ u v, R u v ∧ k u = k p ∧ k v ≠ k p := by
  induction h with
  | refl => exact (e rfl).elim
  | @tail y z _ h ih =>
    by_cases f : k p = k y
    · exact ⟨_,_,h,f.symm,e.symm⟩
    exact ih f

theorem primitive_compare [Finite X] (A : Action M) (P : Primitive M)
    (a b : X) (nb : a ≠ b) (bad : ∀ z, Reach (Arrow M a z) z a) : False := by
  have strong (z : X) (ne : z ≠ a) (u v : X) : Reach (Arrow M a z) u v := by
    let R := Reach (Arrow M a z)
    let s : Setoid X := ⟨fun x y => R x y ∧ R y x,
      ⟨fun _ => ⟨.refl,.refl⟩,fun h => h.symm,fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩⟩
    have st : Stable M s := fun _ f _ _ h => ⟨preserve A f h.1,preserve A f h.2⟩
    exact (P s st z a ne ⟨bad z,.single ⟨id,A.unit,rfl,rfl⟩⟩ u v).1
  let eligible : (X → X) → Prop := fun f => f ∈ M ∧ ∃ u v, f u ≠ f v
  obtain ⟨h,⟨mh,u,v,hn⟩,least⟩ := smallest eligible ⟨id,A.unit,a,b,nb⟩ (fun f => (range f).ncard)
  let s : Setoid X := Setoid.ker (fun x => fun f : ↥M => f.val x = a)
  have st : Stable M s := by
    intro f hf x y he
    funext g
    exact congrFun (show (fun m : ↥M => m.val x = a) = (fun m : ↥M => m.val y = a) from he)
      ⟨_,A.mul g.property hf⟩
  have sep : ¬s (h u) (h v) := by
    intro he
    have e := P s st _ _ hn he a b
    exact nb ((Eq.mp (congrFun (show (fun m : ↥M => m.val a = a) =
      (fun m : ↥M => m.val b = a) from e) ⟨id,A.unit⟩) rfl).symm)
  have : ∃ k ∈ M, a ∈ range k ∧ (∃ i j, k i ≠ k j) ∧ (range k).ncard ≤ (range h).ncard := by
    by_contra no
    apply sep
    funext g
    have le : (range (g.val ∘ h)).ncard ≤ (range h).ncard := by
      rw [range_comp]; exact ncard_image_le
    apply propext
    constructor
    · exact fun e => by_contra fun r => no ⟨_,A.mul g.property mh,⟨u,e⟩,⟨u,v,fun eq => r (eq.symm.trans e)⟩,le⟩
    · exact fun e => by_contra fun r => no ⟨_,A.mul g.property mh,⟨v,e⟩,⟨v,u,fun eq => r (eq.symm.trans e)⟩,le⟩
  obtain ⟨k,mk,ha,⟨i,j,neq⟩,le⟩ := this
  let J := range k
  obtain ⟨z,hz,ne⟩ : ∃ z ∈ J, z ≠ a := by
    by_cases e : k i = a
    · exact ⟨_,⟨j,rfl⟩,fun t => neq (e.trans t.symm)⟩
    exact ⟨_,⟨i,rfl⟩,e⟩
  let G : Set (J → J) := {g | g = id ∨ ∃ f ∈ M, range f ⊆ J ∧ ∀ x : J, (g x).val = f x}
  have act : Action G := by
    refine ⟨Or.inl rfl,?_,?_⟩
    · rintro g l (rfl|⟨f,hf,rf,eg⟩) hl
      · exact hl
      rcases hl with rfl|⟨d,hd,_,el⟩
      · exact Or.inr ⟨f,hf,rf,eg⟩
      exact Or.inr ⟨_,A.mul hf hd,fun _ ⟨w,e⟩ => rf ⟨d w,e⟩,fun w =>
        (eg _).trans (congrArg f (el w))⟩
    · rintro g (rfl|⟨f,hf,rf,eg⟩)
      · exact ⟨⟨a,ha⟩,rfl⟩
      obtain ⟨x,e⟩ := A.fixed hf
      exact ⟨⟨x,rf ⟨x,e⟩⟩,Subtype.ext ((eg _).trans e)⟩
  apply jordan act ⟨a,ha⟩ _ ⟨z,hz⟩ (fun e => ne (congrArg Subtype.val e))
  rintro ⟨x,p,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, k p ≠ k q := by
    by_cases e : k p = k i
    · exact ⟨j,e ▸ neq⟩
    exact ⟨i,e⟩
  obtain ⟨_,_,⟨m,mm,rfl,rfl⟩,ea,ez⟩ := changes (strong z ne p q) k hq
  let g : J → J := fun w => ⟨k (m w),_,rfl⟩
  refine ⟨g,Or.inr ⟨_,A.mul mk mm,fun _ ⟨w,e⟩ => ⟨m w,e⟩,fun _ => rfl⟩,Subtype.ext ea,?_⟩
  have eq : range (k ∘ m ∘ k) = J := by
    refine eq_of_subset_of_ncard_le (fun _ ⟨w,e⟩ => ⟨m (k w),e⟩) ?_
    apply le.trans
    apply least
    obtain ⟨s₁,es⟩ := ha
    obtain ⟨s₂,et⟩ := hz
    exact ⟨A.mul mk (A.mul mm mk),s₂,s₁,by simpa only [comp_apply,es,et,ea] using ez⟩
  intro w
  obtain ⟨l,el⟩ := show w.val ∈ range (k ∘ m ∘ k) from eq.symm ▸ w.property
  exact ⟨⟨k l,l,rfl⟩,Subtype.ext el⟩

theorem compare [Finite X] [Nontrivial X] (A : Action M) (a : X) :
    ∃ z, z ≠ a ∧ ¬Reach (Arrow M a z) z a := by
  classical
  suffices aux : ∀ n, ∀ (Y : Type) [Finite Y] [Nontrivial Y], Nat.card Y = n →
      ∀ (N : Set (Y → Y)), Action N → ∀ y, (∀ z, Reach (Arrow N y z) z y) → False by
    by_contra h
    apply aux _ X rfl M A a
    intro z
    by_cases e : z = a
    · subst z; exact .refl
    exact by_contra (fun u => h ⟨z,e,u⟩)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y fY nt card N B b bad
    by_cases pr : Primitive N
    · obtain ⟨c,hc⟩ := exists_ne b
      exact primitive_compare B pr b c hc.symm bad
    unfold Primitive at pr
    push Not at pr
    obtain ⟨s,hs,u,v,ne,hu,x,y,hx⟩ := pr
    let q := Quotient.mk s
    have : Nontrivial (Quotient s) := ⟨q x,q y,fun e => hx (Quotient.exact e)⟩
    have less : Nat.card (Quotient s) < n := by
      let := Fintype.ofFinite Y
      let := Fintype.ofFinite (Quotient s)
      rw [← card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_surjective_not_injective q Quotient.mk_surjective
        (fun inj => ne (inj (Quotient.sound hu)))
    let L : Set (Quotient s → Quotient s) := {g | ∃ f ∈ N, ∀ w, g (q w) = q (f w)}
    have act : Action L := by
      refine ⟨⟨id,B.unit,fun _ => rfl⟩,?_,?_⟩
      · rintro g k ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
        exact ⟨_,B.mul hi hj,fun w => (congrArg g (ej w)).trans (ei _)⟩
      · rintro g ⟨i,hi,ei⟩
        obtain ⟨w,ew⟩ := B.fixed hi
        exact ⟨q w,(ei w).trans (congrArg q ew)⟩
    apply ih _ less _ rfl L act (q b)
    intro c
    obtain ⟨w,rfl⟩ := (show Surjective q from Quotient.mk_surjective) c
    have lift (i j : Y) (e : Arrow N b w i j) : Arrow L (q b) (q w) (q i) (q j) := by
      obtain ⟨f,hf,rfl,rfl⟩ := e
      exact ⟨Quotient.map (sa := s) (sb := s) f (hs f hf),⟨f,hf,fun _ => rfl⟩,rfl,rfl⟩
    exact ReflTransGen.lift q (fun i j => lift i j) w b (bad w)

end UPTA

