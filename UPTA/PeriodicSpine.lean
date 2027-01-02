module
public import UPTA.Subalgebra

@[expose] public section
namespace UPTA.FiniteWord
open Function Set

variable {S V : Type} {P : Set S} {f : S → S → S} {L : List (Letter S) → S}

def MinimalSubset (f : S → S → S) (L : List (Letter S) → S) (P : Set S) :=
  P.Nonempty ∧ Stable f L P ∧ ∀ T ⊆ P, T.Nonempty → Stable f L T → T = P

def forget (w : List (Letter ↥P)) := w.map (liftSide (fun x : ↥P => x.val))

theorem realization [Finite S] [Finite V] [Nonempty V] (rot : Rotation f L)
    (m : MinimalSubset f L P) (p : V → ↥P) (D : V → Letter ↥P → V → Prop)
    (edges : ∀ v (x y : ↥P), f x.val y.val = (p v).val →
      (∃ u, D v (false,y) u ∧ p u = x) ∨ (∃ u, D v (true,x) u ∧ p u = y)) :
    ∃ (w : List (Letter ↥P)) (ne : w ≠ []) (u : ℕ → V),
      (∀ i, D (u i) (repeatWord w ne i) (u (i+1))) ∧
      ∀ i, (p (u i)).val = L ((forget w).rotate i) := by
  classical
  let g := fun x y : ↥P => (⟨_,m.2.1.1 _ x.property _ y.property⟩ : ↥P)
  have h (w : List (Letter ↥P)) (ne : w ≠ []) : L (forget w) ∈ P := by
    apply m.2.1.2 _ (by simpa [forget] using ne)
    intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact x.2.property
  let N := fun w : List (Letter ↥P) => if e : w ≠ [] then (⟨_,h w e⟩ : ↥P)
    else p (Classical.arbitrary V)
  have eq (w : List (Letter ↥P)) (ne : w ≠ []) : (N w).val = L (forget w) := by
    unfold N;rw [dite_eq_left ne]
  have changeCtx (c : Letter ↥P) (x : ↥P) :
      (ctx g c x).val = ctx f (liftSide (fun y : ↥P => y.val) c) x.val := by
    rcases c with ⟨(_|_),s⟩ <;> rfl
  have rn : Rotation g N := by
    intro c l
    apply Subtype.ext
    rw [eq _ (by simp),changeCtx,eq _ (by simp)]
    simp only [forget,List.map_cons,List.map_append,List.map_nil]
    exact rot _ _
  have mn : Minimal g N := by
    intro T cl ne x
    have sub : Subtype.val '' T = P := by
      apply m.2.2 _ (image_subset_iff.mpr (fun a _ => a.property)) (ne.image _)
      constructor
      · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
        exact ⟨_,cl.1 a ha b hb,rfl⟩
      intro w nw mem
      have lift (c : {c // c ∈ w}) :
          ∃ d : Letter ↥P, d.2 ∈ T ∧ liftSide (fun a : ↥P => a.val) d = c.val := by
        obtain ⟨a,ha,e⟩ := mem c.val c.property
        exact ⟨(c.val.1,a),ha,Prod.ext rfl e⟩
      choose l ht he using lift
      let z := w.attach.map l
      have fz : forget z = w := by
        simp only [forget,z,List.map_map,comp_def,he]
        exact List.attach_map_subtype_val _
      have nz : z ≠ [] := fun e => nw (by rw [← fz,e];rfl)
      have sz : ∀ c ∈ z, c.2 ∈ T := by
        intro c hc
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
        exact ht b
      exact ⟨_,cl.2 z nz sz,by rw [eq _ nz,fz]⟩
    obtain ⟨y,hy,e⟩ := show x.val ∈ Subtype.val '' T by rw [sub];exact x.property
    exact (show y = x from Subtype.ext e) ▸ hy
  let E := fun v c u => D v c u ∧ ctx g c (p u) = p v
  have ce : Covers g p E := by
    intro v x y e
    rcases edges v x y (congrArg Subtype.val e) with ⟨u,d,rfl⟩|⟨u,d,rfl⟩
    · exact Or.inl ⟨u,⟨d,e⟩,rfl⟩
    exact Or.inr ⟨u,⟨d,e⟩,rfl⟩
  obtain ⟨w,nw,u,path,a⟩ := spine rn mn ce (fun _ _ _ e => e.2)
  refine ⟨w,nw,u,fun i => (path i).1,fun i => ?_⟩
  rw [a,eq _ (mt List.rotate_eq_nil_iff.mp nw)]
  exact congrArg L (List.map_rotate ..)

end UPTA.FiniteWord
