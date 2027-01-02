module
public import UPTA.Comparison

@[expose] public section
namespace UPTA
open Function Relation Set


variable {X V C : Type}

inductive Walk (E : V → C → V → Prop) : V → List C → V → Prop
  | nil (v) : Walk E v [] v
  | cons {v c u l w} : E v c u → Walk E u l w → Walk E v (c::l) w

variable {E : V → C → V → Prop} {v u w : V} {l r : List C}

theorem Walk.join (p : Walk E v l u) (q : Walk E u r w) : Walk E v (l ++ r) w := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

def product (h : C → X → X) : List C → X → X
  | [] => id
  | c::l => h c ∘ product h l

theorem prod_append (h : C → X → X) (l r : List C) :
    product h (l ++ r) = product h l ∘ product h r := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.cons_append,product,ih]; rfl

variable {M : Set (X → X)} {h : C → X → X}

theorem prod_mem (A : Action M) (hm : ∀ c, h c ∈ M) (l : List C) : product h l ∈ M := by
  induction l with
  | nil => exact A.unit
  | cons c l ih => exact A.mul (hm c) ih

theorem Walk.compat {p : V → X} (e : ∀ v c w, E v c w → h c (p w) = p v)
    (a : Walk E v l w) : product h l (p w) = p v := by
  induction a with
  | nil => rfl
  | cons j _ ih => rw [product,comp_apply,ih]; exact e _ _ _ j

-- A minimum image admits an identity on that image and left inverses.
theorem retract [Finite X] {B : Set (X → X)} (mult : ∀ {f g}, f ∈ B → g ∈ B → f ∘ g ∈ B)
    {k : X → X} (hk : k ∈ B)
    (low : ∀ g ∈ B, (range k).ncard ≤ (range g).ncard) :
    ∃ e ∈ B, range e ⊆ range k ∧ (∀ x ∈ range k, e x = x) ∧
    ∀ g ∈ B, range g ⊆ range k → ∃ b ∈ B, ∀ x ∈ range k, b (g x) = x := by
  let I := range k
  let H := {f : X → X // f ∈ B ∧ range f ⊆ I}
  have cancel (f : H) : InjOn f.val I := by
    let g : ↥I → ↥I := fun i => ⟨_,f.property.2 ⟨i,rfl⟩⟩
    have eq : range (f.val ∘ k) = I :=
      eq_of_subset_of_ncard_le (fun _ ⟨w,e⟩ => f.property.2 ⟨k w,e⟩) (low _ (mult f.property.1 hk))
    have onto : Surjective g := by
      intro y
      obtain ⟨x,ex⟩ := show y.val ∈ range (f.val ∘ k) by rw [eq]; exact y.property
      exact ⟨⟨_,x,rfl⟩,Subtype.ext ex⟩
    intro x hx y hy h
    exact congrArg Subtype.val (Finite.injective_iff_surjective.mpr onto
      (show g ⟨x,hx⟩ = g ⟨y,hy⟩ from Subtype.ext h))
  let L : H → H → H := fun f g =>
    ⟨_,mult f.property.1 g.property.1,fun _ ⟨w,e⟩ => f.property.2 ⟨g.val w,e⟩⟩
  have full (f : H) : Surjective (L f) := by
    apply Finite.surjective_of_injective
    intro g j e
    exact Subtype.ext (funext fun x => cancel f (g.property.2 ⟨x,rfl⟩)
      (j.property.2 ⟨x,rfl⟩) (congrFun (congrArg Subtype.val e) x))
  let K : H := ⟨k,hk,Subset.rfl⟩
  obtain ⟨e,he⟩ := full K K
  have fix (x) (hx : x ∈ I) : e.val x = x :=
    cancel K (e.property.2 ⟨x,rfl⟩) hx (congrFun (congrArg Subtype.val he) x)
  refine ⟨_,e.property.1,e.property.2,fix,?_⟩
  intro g mg rg
  let G : H := ⟨g,mg,rg⟩
  obtain ⟨b,hb⟩ := full G e
  refine ⟨_,b.property.1,fun x hx => cancel G (b.property.2 ⟨g x,rfl⟩) hx ?_⟩
  exact (congrFun (congrArg Subtype.val hb) (g x)).trans (fix _ (rg ⟨x,rfl⟩))

theorem obstruction [Finite X] (A : Action M) {a z : X} (no : ¬ Reach (Arrow M a z) z a)
    (cover : ∀ x, ∃ t ∈ M, t a = x ∧ ∃ b ∈ M, b (t a) = a ∧ b (t z) = z) : False := by
  let R := Reach (Arrow M a z)
  obtain ⟨x,_,low⟩ := smallest (fun _ : X => True) ⟨a,trivial⟩ (fun y => {p | R y p}.ncard)
  obtain ⟨t,ht,rfl,b,hb,ba,bz⟩ := cover x
  have s : {p | R (t z) p} ⊂ {p | R (t a) p} := by
    refine ⟨fun _ h => ReflTransGen.head ⟨t,ht,rfl,rfl⟩ h,fun u => no ?_⟩
    have e := preserve A hb (show R (t z) (t a) from u (show R (t a) (t a) from .refl))
    rwa [bz,ba] at e
  exact Nat.not_lt_of_ge (low _ trivial) (ncard_lt_ncard s)

-- The base point may be fixed in advance.
theorem constant [Finite X] (A : Action M) (hm : ∀ c, h c ∈ M)
    {p : V → X} (onto : Surjective p) (compat : ∀ v c w, E v c w → h c (p w) = p v)
    (strong : ∀ v w, ∃ l, Walk E v l w) (edge : ∃ v c w, E v c w) (o : V) :
    ∃ l, l ≠ [] ∧ Walk E o l o ∧ ∀ x, product h l x = p o := by
  let B : Set (X → X) := {g | ∃ l, l ≠ [] ∧ Walk E o l o ∧ product h l = g}
  have mult : ∀ {f g}, f ∈ B → g ∈ B → f ∘ g ∈ B := by
    rintro f g ⟨l,n,w,rfl⟩ ⟨m,_,t,rfl⟩
    exact ⟨_,by simp [n],w.join t,prod_append h l m⟩
  have non : B.Nonempty := by
    obtain ⟨v,c,w,d⟩ := edge
    obtain ⟨s,hs⟩ := strong o v
    obtain ⟨t,ht⟩ := strong w o
    exact ⟨_,_,by simp,hs.join (.cons d ht),rfl⟩
  obtain ⟨k,hk,low⟩ := smallest (fun g => g ∈ B) non (fun g => (range g).ncard)
  obtain ⟨e,he,sub,fix,inv⟩ := retract mult hk low
  obtain ⟨l,nl,wl,rfl⟩ := he
  let e := product h l
  let I := range k
  have ea : e (p o) = p o := wl.compat compat
  let a : ↥I := ⟨_,sub ⟨_,ea⟩⟩
  by_cases nt : Nontrivial ↥I
  · let pr : X → ↥I := fun x => ⟨_,sub ⟨x,rfl⟩⟩
    let L : Set (↥I → ↥I) := {g | ∃ f ∈ M, ∀ x, g x = pr (f x.val)}
    have em : e ∈ M := prod_mem A hm l
    have act : Action L := by
      refine ⟨⟨id,A.unit,fun i => Subtype.ext (fix _ i.property).symm⟩,?_,?_⟩
      · rintro g j ⟨f,hf,fg⟩ ⟨d,hd,dj⟩
        exact ⟨_,A.mul hf (A.mul em hd),fun w => (congrArg g (dj w)).trans (fg _)⟩
      · rintro g ⟨f,hf,fg⟩
        obtain ⟨x,ex⟩ := A.fixed (A.mul em hf)
        exact ⟨pr (f x),(fg _).trans (congrArg (pr ∘ f) ex)⟩
    obtain ⟨z,_,no⟩ := compare act a
    have bad : ¬Reach (Arrow M (p o) z.val) z.val (p o) := by
      intro hret
      have lift : Arrow M (p o) z.val ≤ onFun (Arrow L a z) pr := by
        rintro x y ⟨f,hf,rfl,rfl⟩
        exact ⟨fun i => pr (f i),⟨f,hf,fun _ => rfl⟩,rfl,rfl⟩
      have ret : Reach (Arrow L a z) (pr z.val) (pr (p o)) := ReflTransGen.lift pr lift _ _ hret
      rw [show pr z.val = z from Subtype.ext (fix _ z.property),
        show pr (p o) = a from Subtype.ext ea] at ret
      exact no ret
    exfalso
    apply obstruction A bad
    intro x
    obtain ⟨v,rfl⟩ := onto x
    obtain ⟨s,hs⟩ := strong o v
    obtain ⟨t,ht⟩ := strong v o
    let g := e ∘ product h s ∘ product h t
    have mg : g ∈ B := ⟨_,by simp [nl],wl.join (hs.join ht),by rw [prod_append,prod_append]⟩
    obtain ⟨b,mb,left⟩ := inv g mg (fun _ ⟨w,ew⟩ => sub ⟨product h s (product h t w),ew⟩)
    obtain ⟨j,_,_,rfl⟩ := mb
    exact ⟨_,prod_mem A hm t,ht.compat compat,_,A.mul (prod_mem A hm j) (A.mul em (prod_mem A hm s)),
      left _ a.property,left _ z.property⟩
  · have ss := not_nontrivial_iff_subsingleton.mp nt
    exact ⟨l,nl,wl,fun x => congrArg Subtype.val (ss.elim (⟨_,sub ⟨x,rfl⟩⟩ : ↥I) a)⟩

end UPTA

