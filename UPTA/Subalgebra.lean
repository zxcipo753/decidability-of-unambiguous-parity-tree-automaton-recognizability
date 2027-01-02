module
public import UPTA.Spine

@[expose] public section
namespace UPTA
open Function Relation Set


variable {X : Type} {f : X → X → X} {val : (ℕ → Letter X) → X} {P : Set X}

def MinimalSet (f : X → X → X) (val : (ℕ → Letter X) → X) (P : Set X) :=
  P.Nonempty ∧ Closed f val P ∧ ∀ T ⊆ P, T.Nonempty → Closed f val T → T = P

theorem minimal_set [Finite X] (cl : Closed f val P) (ne : P.Nonempty) :
    ∃ T ⊆ P, MinimalSet f val T := by
  obtain ⟨T,⟨sub,h,g⟩,low⟩ := smallest (fun T => T ⊆ P ∧ T.Nonempty ∧ Closed f val T)
    ⟨P,Subset.rfl,ne,cl⟩ Set.ncard
  exact ⟨T,sub,h,g,fun U i n c => eq_of_subset_of_ncard_le i (low U ⟨i.trans sub,n,c⟩)⟩

def liftSide {Y : Type} (e : X → Y) (c : Letter X) : Letter Y := (c.1,e c.2)

theorem Periodic.map {Y : Type} {w : ℕ → X} (h : Periodic w) (e : X → Y) : Periodic (e ∘ w) := by
  obtain ⟨n,p,a⟩ := h
  exact ⟨n,p,fun i => congrArg e (a i)⟩

abbrev raw (w : ℕ → Letter ↥P) := liftSide (fun x : ↥P => x.val) ∘ w

def restrictF (h : Closed f val P) (x y : ↥P) : ↥P := ⟨_,h.1 _ x.property _ y.property⟩

open Classical in
noncomputable def restrictV (h : Closed f val P) (w : ℕ → Letter ↥P) : ↥P :=
  if e : Periodic w then ⟨_,h.2 (raw w) (e.map _) (fun i => (w i).2.property)⟩ else (w 0).2

theorem restrict_eq (h : Closed f val P) {w : ℕ → Letter ↥P} (e : Periodic w) :
    (restrictV h w).val = val (raw w) := by rw [restrictV,dite_eq_left e]

theorem restrict_simple (m : MinimalSet f val P) :
    Simple (restrictF m.2.1) (restrictV m.2.1) := by
  intro S cl ne x
  let T := Subtype.val '' S
  have eq : T = P := by
    apply m.2.2 _ (image_subset_iff.mpr (fun a _ => a.property)) (ne.image _)
    constructor
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact ⟨_,cl.1 a ha b hb,rfl⟩
    intro w p side
    have sub : ∀ i, (w i).2 ∈ P := by
      intro i
      obtain ⟨a,_,e⟩ := side i
      exact e ▸ a.property
    let u : ℕ → Letter ↥P := fun i => ((w i).1,⟨_,sub i⟩)
    have per : Periodic u := by
      obtain ⟨n,hn,e⟩ := p
      exact ⟨n,hn,fun i => Prod.ext (congrArg (@Prod.fst Bool X) (e i)) (Subtype.ext (congrArg (@Prod.snd Bool X) (e i)))⟩
    have su (i) : (u i).2 ∈ S := by
      obtain ⟨a,ha,e⟩ := side i
      exact (show a = (u i).2 from Subtype.ext e) ▸ ha
    exact ⟨_,cl.2 _ per su,restrict_eq m.2.1 per⟩
  obtain ⟨a,ha,e⟩ := show x.val ∈ T by rw [eq];exact x.property
  exact (show a = x from Subtype.ext e) ▸ ha

theorem restrict_rotate (h : Closed f val P)
    (r : ∀ w, Periodic w → (∀ i, (w i).2 ∈ P) →
      val w = ctx f (w 0) (val (shift w 1))) : Rotates (restrictF h) (restrictV h) := by
  intro w per
  apply Subtype.ext
  rw [restrict_eq h per,r (raw w) (per.map _) (fun i => (w i).2.property)]
  change ctx f (raw w 0) (val (raw (shift w 1))) = _
  rw [← restrict_eq h (per.shifted 1)]
  have E (c : Letter ↥P) (x : ↥P) :
      ctx f (liftSide (fun y : ↥P => y.val) c) x.val = (ctx (restrictF h) c x).val := by
    rcases c with ⟨_|_,s⟩ <;> rfl
  exact E _ _

end UPTA

