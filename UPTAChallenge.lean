module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
namespace Parity
def Often (P : ℕ → Prop) := ∀ a, ∃ i ≥ a, P i
def Peak (p : ℕ → ℕ) (h : ℕ) :=
  (∃ a, ∀ i ≥ a, p i ≤ h) ∧ Often (fun i => p i = h)
def Wins (p : ℕ → ℕ) := ∃ h, h % 2 = 0 ∧ Peak p h
theorem peak_unique {p : ℕ → ℕ} {h k : ℕ} (a : Peak p h) (b : Peak p k) : h = k := by
  obtain ⟨⟨m, u⟩, v⟩ := a; obtain ⟨⟨l, w⟩, z⟩ := b; obtain ⟨i, hi, e⟩ := v l
  obtain ⟨j, hj, f⟩ := z m; have := w i hi; have := u j hj; omega
theorem wins_tail {p q : ℕ → ℕ} (a : ℕ) (eq : ∀ i ≥ a, p i = q (i-a)) :
    Wins p ↔ Wins q := by
  constructor
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m, fun j hj => ?_⟩, fun j => ?_⟩
    · simpa [eq (j+a) (by omega)] using u (j+a) (by omega)
    · obtain ⟨i, hi, f⟩ := v (j+a); exact ⟨i-a, by omega, (eq i (by omega)).symm.trans f⟩
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m+a, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [eq j (by omega)]; exact u _ (by omega)
    · obtain ⟨i, hi, f⟩ := v j
      exact ⟨i+a, by omega, by simpa [eq (i+a) (by omega)] using (show q i = h from f)⟩
def Chain {D : Type} (u : ℕ → List D) := ∀ n, ∃ d, u (n+1) = d :: u n
def Branch {D : Type} (u : ℕ → List D) := u 0 = [] ∧ Chain u
def AllWin {D : Type} (p : List D → ℕ) := ∀ u, Branch u → Wins (fun i => p (u i))
structure TreeAut (D S Q : Type) where
  start : Q
  color : Q → ℕ
  edge : Q → S → (D → Q) → Prop
def Run {D S Q : Type} (A : TreeAut D S Q) (t : List D → S) (r : List D → Q) :=
  r [] = A.start ∧ ∀ v, A.edge (r v) (t v) (fun d => r (d :: v))
def Lang {D S Q : Type} (A : TreeAut D S Q) (t : List D → S) :=
  ∃ r, Run A t r ∧ AllWin (A.color ∘ r)
def nodes {D : Type} (δ : ℕ → D) : ℕ → List D
  | 0 => []
  | n+1 => δ n :: nodes δ n
structure Contest (X A D : Type) where
  legal : X → A → Prop
  next : X → A → D → X
  color : A → ℕ
  result : X → A → D → Option Bool
open scoped Classical in
def ceilingGame {X A D : Type} (G : Contest X A D) (k : ℕ) (b : Bool) (P : X → Prop) [DecidablePred P] : Contest X A D :=
  { G with result := fun x a d =>
      if G.result x a d = none ∧ G.color a = k then
        some (if P (G.next x a d) then !b else b)
      else G.result x a d }
def expand {X : Type} (F : (X → Bool) → X → Bool) (p : X → Bool) (x : X) := p x || F p x
def saturate {X : Type} (F : (X → Bool) → X → Bool) : ℕ → (X → Bool) → X → Bool
  | 0, p => p
  | m+1, p => saturate F m (expand F p)
def Below {G : Type} [Monoid G] (f g : G) := ∃ a b : G, f = a * g * b
abbrev Label (C : Type) (r : ℕ) := Fin (r+1) × (C → Fin 3)
structure Mat (Q L : Type) where
  edge : Q → Q → L → Prop
theorem mat_ext {Q L : Type} {a b : Mat Q L} (h : ∀ p q l, a.edge p q l ↔ b.edge p q l) : a = b := by
  cases a; cases b; exact congrArg Mat.mk (funext fun p => funext fun q => funext fun l => propext (h p q l))
instance {Q L : Type} [Finite Q] [Finite L] : Finite (Mat Q L) :=
  Finite.of_injective Mat.edge (fun a b h => mat_ext (by rw [h]; simp))
section
variable {Q L : Type} [SemilatticeSup L] [OrderBot L]
def compose (a b : Mat Q L) : Mat Q L :=
  ⟨fun p q l => ∃ m u v, a.edge p m u ∧ b.edge m q v ∧ l = u ⊔ v⟩
def diag : Mat Q L := ⟨fun p q l => p = q ∧ l = ⊥⟩
instance : Monoid (Mat Q L) where
  mul := compose
  one := diag
  mul_assoc a b c := by
    apply mat_ext; intro p q l; constructor
    · rintro ⟨i,_,w,⟨j,u,v,A,B,rfl⟩,C,rfl⟩; exact ⟨j,u,v ⊔ w,A,⟨i,v,w,B,C,rfl⟩,sup_assoc ..⟩
    · rintro ⟨j,u,_,A,⟨i,v,w,B,C,rfl⟩,rfl⟩; exact ⟨i,u ⊔ v,w,⟨j,u,v,A,B,rfl⟩,C,(sup_assoc ..).symm⟩
  one_mul a := by
    apply mat_ext; intro p q l; constructor
    · rintro ⟨_,_,u,⟨rfl,rfl⟩,e,rfl⟩; simpa
    · exact fun e => ⟨p,⊥,l,⟨rfl,rfl⟩,e,(bot_sup_eq l).symm⟩
  mul_one a := by
    apply mat_ext; intro p q l; constructor
    · rintro ⟨_,u,_,e,⟨rfl,rfl⟩,rfl⟩; simpa
    · exact fun e => ⟨q,l,⊥,e,⟨rfl,rfl⟩,(sup_bot_eq l).symm⟩
def loops (P : L → Prop) (a : Mat Q L) : Mat Q L :=
  ⟨fun p q l => p = q ∧ a.edge p q l ∧ P l⟩
end
abbrev Letter (Q C : Type) (r : ℕ) := Mat Q (Label C r)
structure Reader (A Z : Type) where
  start : Z
  step : Z → A → Z
  accept : Z → Bool
def scanWord {A Z : Type} (M : Reader A Z) (w : List A) := w.foldl M.step M.start
def seedSet {Z : Type} (b : Bool) (z : Z) : Finset Z := if b then {z} else ∅
def concatenate {A Y Z : Type} [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) :
    Reader A (Y × Finset Z) where
  start := (M.start,seedSet (M.accept M.start) N.start)
  step p a :=
    let q := M.step p.1 a
    (q,seedSet (M.accept q) N.start ∪ p.2.image (fun z => N.step z a))
  accept p := decide (∃ z ∈ p.2, N.accept z = true)
def productReader {G : Type} [Monoid G] [DecidableEq G] (x : G) (required : Bool) : Reader G (G × Bool) where
  start := (1,false)
  step u a := (u.1*a,true)
  accept u := decide (u.1 = x) && (!required || u.2)
abbrev FactorMemory (G : Type) :=
  ((((G × Bool) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)
def factorReader {G : Type} [Monoid G] [DecidableEq G] (x f y : G) : Reader G (FactorMemory G) :=
  let H := productReader f true
  concatenate (concatenate (concatenate (concatenate (productReader x false) H) H) H)
    (productReader y false)
structure Bits (Q L : Type) where
  cell : Q → Q → L → Bool
def unpack {Q L : Type} (B : Bits Q L) : Mat Q L := ⟨fun x y l => B.cell x y l = true⟩
theorem bits_injective {Q L : Type} : Function.Injective (@unpack Q L) := by
  rintro ⟨A⟩ ⟨B⟩ e; apply congrArg Bits.mk; funext x y l
  apply Bool.eq_iff_iff.mpr; exact Iff.of_eq (congrArg (fun M => M.edge x y l) e)
instance {Q L : Type} [Finite Q] [Finite L] : Finite (Bits Q L) :=
  Finite.of_injective unpack bits_injective
instance {Q L : Type} [Fintype Q] [Fintype L] : DecidableEq (Bits Q L) := fun x y =>
  decidable_of_iff (x.cell = y.cell) ⟨fun e => by cases x; cases y; congr,congrArg Bits.cell⟩
section
variable {Q L : Type} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L]
def bitsOne : Bits Q L := ⟨fun x y l => decide (x = y ∧ l = ⊥)⟩
def bitsMul (a b : Bits Q L) : Bits Q L :=
  ⟨fun x y l => decide (∃ m u v, a.cell x m u = true ∧ b.cell m y v = true ∧ l = u ⊔ v)⟩
omit [Fintype Q] [Fintype L] in
theorem unpack_one : unpack (bitsOne : Bits Q L) = 1 := by
  apply mat_ext; intro p q l; exact decide_eq_true_iff ..
omit [DecidableEq Q] in
theorem unpack_mul (a b : Bits Q L) : unpack (bitsMul a b) = unpack a * unpack b := by
  apply mat_ext; intro p q l; exact decide_eq_true_iff ..
instance : Monoid (Bits Q L) where
  one := bitsOne
  mul := bitsMul
  one_mul a := bits_injective (show unpack (bitsMul bitsOne a) = _ by
    rw [unpack_mul,unpack_one,one_mul])
  mul_one a := bits_injective (show unpack (bitsMul a bitsOne) = _ by
    rw [unpack_mul,unpack_one,mul_one])
  mul_assoc a b c := bits_injective (show unpack (bitsMul (bitsMul a b) c) =
      unpack (bitsMul a (bitsMul b c)) by simp only [unpack_mul,mul_assoc])
def bitsSharp (test : L → Bool) (f : Bits Q L) :=
  let loops : Bits Q L := ⟨fun x y l => (x == y) && f.cell x y l && test l⟩
  f * loops * f
end
def noInc {C : Type} [Fintype C] {r : ℕ} (l : Label C r) :=
  decide (∀ c, l.2 c ≠ 1)
inductive Term (A : Type) where
  | leaf (test : A → Prop) (out : ℕ)
  | sum (T U : Term A)
  | count (T : Term A)
  | restart (test : A → Prop) (out : ℕ) (T : Term A)
def Memory {A : Type} : Term A → Type
  | .leaf .. => Bool
  | .sum T U => Option Bool × Memory T × Memory U
  | .count T => ℕ × Memory T
  | .restart _ _ T => Memory T
def Offer {A : Type} : Term A → Type
  | .leaf .. => Unit
  | .sum T U => Sum (Offer T) (Offer U)
  | .count T => Bool × Offer T
  | .restart _ _ T => Option (Offer T)
def fresh {A : Type} : (T : Term A) → Memory T
  | .leaf .. => false
  | .sum T U => (none,fresh T,fresh U)
  | .count T => (0,fresh T)
  | .restart _ _ T => fresh T
def enabled {A : Type} (n : ℕ) (a : A) : (T : Term A) → Memory T → Offer T → Prop
  | .leaf g _, x, _ => x = false ∧ g a
  | .sum T U, x, m =>
    Sum.elim (fun l => x.1 ≠ some true ∧ enabled n a T x.2.1 l)
      (fun r => x.1 ≠ some false ∧ enabled n a U x.2.2 r) m
  | .count T, x, m =>
    if m.1 then x.1 < n ∧ enabled n a T (fresh T) m.2 else enabled n a T x.2 m.2
  | .restart g _ T, x, m => Option.elim m (g a) (enabled n a T x)
namespace Effective
instance {G : Type} [Monoid G] [Fintype G] [DecidableEq G] (x y : G) : Decidable (Below x y) :=
  inferInstanceAs (Decidable (∃ a b : G, x = a * y * b))
def ideal {G : Type} [Monoid G] [Fintype G] [DecidableEq G] (x : G) := Finset.univ.filter (fun y => Below y x)
def size {G : Type} [Monoid G] [Fintype G] [DecidableEq G] (x : G) := (ideal x).card
def bitEquiv {Q L : Type} : (Q → Q → L → Bool) ≃ Bits Q L := ⟨Bits.mk,Bits.cell,fun _ => rfl,fun _ => rfl⟩
instance {Q L : Type} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] : Fintype (Bits Q L) :=
  Fintype.ofEquiv _ bitEquiv
abbrev B (Q C : Type) (r : ℕ) := Bits Q (Label C r)
section
variable {G : Type} [Monoid G] [Finite G]
def Return (p a x : G) := p*x = p ∧ Below x p ∧ Below a x ∧ ∃ z, x = a*z
instance [Fintype G] [DecidableEq G] (p a x : G) : Decidable (Return p a x) := by unfold Return; infer_instance
end
section
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
def unstable (x : B Q C r) :=
  ∃ f, Below x f ∧ Below f x ∧ f*f = f ∧ bitsSharp noInc f ≠ f
instance (x : B Q C r) : Decidable (unstable x) := by unfold unstable; apply Fintype.decidableExistsFintype
def Hit (start : Q) (pre p a : B Q C r) :=
  ¬ unstable p ∧ ∃ x, Return p a x ∧ ∃ q l u,
    pre.cell start q l = true ∧ x.cell q q u = true ∧ noInc u = true ∧
    0 < u.1.val ∧ (u.1.val-1)%2 = 0
instance (start : Q) (pre p a : B Q C r) : Decidable (Hit start pre p a) := by
  unfold Hit; refine @instDecidableAnd _ _ inferInstance ?_; apply Fintype.decidableExistsFintype
local notation "M" => B Q C r
abbrev Parcel (Q C : Type) (r : ℕ) := List (Letter Q C r) × B Q C r
abbrev Batch (Q C : Type) (r : ℕ) := List (Parcel Q C r)
local notation "W" => Batch Q C r
def seq (l : W) := l.map Prod.snd
def value (l : W) := (seq l).prod
abbrev Request (G : Type) := Option (G × G × G)
abbrev Bank (G : Type) := G × (G → G → G → FactorMemory G)
def bank (l : W) : Bank M :=
  (value l,fun x f y => scanWord (factorReader x f y) (seq l))
def add (b : Bank M) (a : M) : Bank M :=
  (b.1 * a,fun x f y => (factorReader x f y).step (b.2 x f y) a)
def Can (b : Bank M) (x f y : M) :=
  f*f = f ∧ Below b.1 f ∧ Below f b.1 ∧ (factorReader x f y).accept (b.2 x f y) = true
instance (b : Bank M) (x f y : M) : Decidable (Can b x f y) := by unfold Can; infer_instance
def emit (m : ℕ) (b : Bank M) (d : Request M) : Option M :=
  if size b.1 < m then some b.1 else
  match d with
  | none => none
  | some (x,f,y) =>
    if unstable b.1 ∧ Can b x f y then some (x * bitsSharp noInc f * y) else none
def Tower (A : Type) : ℕ → Type
  | 0 => Unit
  | m+1 => A × Tower A m
instance {A : Type} [Fintype A] : (m : ℕ) → Fintype (Tower A m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => @instFintypeProd A (Tower A m) _ (by exact instFintypeTower m)
def fill {A : Type} (a : A) : (m : ℕ) → Tower A m
  | 0 => ()
  | m+1 => (a,fill a m)
def summarize : {m : ℕ} → Tower (Bank M) m → M
  | 0, _ => 1
  | _+1, (b,t) => summarize t * b.1
def pulse (p : Q) (j : ℕ) (pre b a : M) : ℕ := if Hit p pre b a then 2*j+2 else 2*j+1
def cascade (p : Q) (j : ℕ) : {m : ℕ} → Tower (Bank M) m → M → Tower (Request M) m →
    Tower (Bank M) m × ℕ
  | 0, _, _, _ => ((),2*j+1)
  | m+1, (b,t), a, (d,s) =>
    let c := add b a
    match emit (m+1) c d with
    | none => ((c,t),pulse p j (summarize t * b.1) b.1 a)
    | some z =>
      let u := cascade p (j+1) t z s
      ((bank [],u.1),u.2)
abbrev Depth (Q C : Type) (r : ℕ) [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] :=
  Fintype.card (B Q C r)
def computeParity {X A D : Type} [Fintype X] [Fintype A] [Fintype D] (enabled : X → A → Bool) : ℕ → Contest X A D → X → Bool
  | 0, G => fun x => decide (∃ a, enabled x a = true ∧ ∀ d, G.result x a d = some true)
  | k+1, G =>
    let b := decide (k % 2 = 0)
    let F := fun p x =>
      computeParity enabled k (ceilingGame G k b (fun z => p z = true)) x == (!b)
    let bad := saturate F (Fintype.card X) (fun _ => false)
    fun x => if bad x then !b else b
def clip (n : ℕ) (k : ℕ) : Fin (n+1) := ⟨min k n,Nat.lt_succ_of_le (min_le_right ..)⟩
abbrev enumerateMaps (Y T : Type) [Fintype Y] [Fintype T] [DecidableEq Y] :
    Fintype (Y → T) := Pi.instFintype
instance : Fintype (Bank M) :=
  let f := enumerateMaps M (FactorMemory M)
  let g := @enumerateMaps M (M → FactorMemory M) _ f _
  let h := @enumerateMaps M (M → M → FactorMemory M) _ g _
  @instFintypeProd _ _ _ h
end
structure Scanner (A S : Type) (r : ℕ) where
  init : S
  step : S → A → S
  color : S → Fin r
structure Choices (A Q : Type) (r : ℕ) where
  init : Q
  step : Q → A → Q → Fin r → Bool
section
variable {Q A S : Type} {r : ℕ}
def Scans (F : Scanner A S r) (w : ℕ → A) :=
  ∃ u : ℕ → S, u 0 = F.init ∧ (∀ i, u (i+1) = F.step (u i) (w i)) ∧
    Wins (fun i => (F.color (u i)).val)
def Admits (F : Choices A Q r) (w : ℕ → A) :=
  ∃ (u : ℕ → Q) (c : ℕ → Fin r), u 0 = F.init ∧
    (∀ i, F.step (u i) (w i) (u (i+1)) (c i) = true) ∧ Wins (fun i => (c i).val)
theorem scans_iff (F : Scanner A S r) (w : ℕ → A) (u : ℕ → S) (init : u 0 = F.init)
    (step : ∀ i, u (i+1) = F.step (u i) (w i)) :
    Scans F w ↔ Wins (fun i => (F.color (u i)).val) := by sorry
def relation (F : Choices A Q r) (a : A) : B Q Empty r :=
  ⟨fun p q l => decide (∃ k, F.step p a q k = true ∧ l.1.val = k.val + 1)⟩
variable [Fintype Q] [DecidableEq Q]
local notation "N" => Depth Q Empty r
abbrev Atlas (Q : Type) (r : ℕ) [Fintype Q] [DecidableEq Q] :=
  Tower (Bank (B Q Empty r)) (Depth Q Empty r) × Fin (2*Depth Q Empty r+1)
def determinize (F : Choices A Q r) : Scanner A (Atlas Q r) (2*N+1) where
  init := (fill (bank []) N,clip _ 0)
  step u a :=
    let out := cascade F.init 0 u.1 (relation F a) (fill none N)
    (out.1,clip (2*N) out.2)
  color u := u.2
theorem determinize_iff (F : Choices A Q r) (w : ℕ → A) :
    Scans (determinize F) w ↔ Admits F w := by sorry
end
structure Pairs (A I : Type) where
  green : I → A → Bool
  red : I → A → Bool
section
variable {A I Q D S : Type} (P : Pairs A I)
def Meets (w : ℕ → A) := ∃ i, Often (fun j => P.green i (w j) = true) ∧
  ∃ b, ∀ j ≥ b, P.red i (w j) = false
def mark (i : I) (a : A) : Fin 4 := if P.red i a then 3 else if P.green i a then 2 else 1
def pairChoices [DecidableEq I] : Choices A (Option I) 4 where
  init := none
  step q a t l :=
    match t with
    | none => false
    | some i => decide ((q = none ∨ q = some i) ∧ l = mark P i a)
theorem pairs_iff [DecidableEq I] (w : ℕ → A) :
    Admits (pairChoices P) w ↔ Meets P w := by sorry
end
section
open scoped Classical
def FairPairs {A : Type} (P : Pairs A ℕ) (S : Finset ℕ) (a : ℕ → A) :=
  ∃ i ∈ S, Often (fun j => P.green i (a j) = true) ∧
    ∃ b, ∀ j ≥ b, P.red i (a j) = false
theorem flip {a : ℕ → ℕ} {k : ℕ} (bd : ∀ i, a i ≤ k) :
    Wins (fun i => a i + 1) ↔ ¬ Wins a := by sorry
structure Board (X A D : Type) where
  start : X
  legal : X → A → Prop
  next : X → A → D → X
def boardContest {X A D S : Type} {r : ℕ} (B : Board X A D) (F : Scanner A S r) : Contest (X × S) (A × Fin r) D where
  legal x a := B.legal x.1 a.1 ∧ a.2 = F.color x.2
  color a := a.2.val + 1
  next x a d := (B.next x.1 a.1 d,F.step x.2 a.1)
  result _ _ _ := none
def restrictPairs {A : Type} (P : Pairs A ℕ) (S : Finset ℕ) : Pairs A (↥S) :=
  ⟨fun i => P.green i.val,fun i => P.red i.val⟩
def reject {A : Type} (u v : A → ℕ) : Pairs A ℕ :=
  let c := fun i a => if i%2 = 0 then u a else v a
  ⟨fun i a => decide (c i a = i/2 ∧ (i/2)%2 = 1),fun i a => decide (i/2 < c i a)⟩
def tests (h : ℕ) := Finset.range (2*(h+1))
theorem reject_iff {A : Type} {u v : A → ℕ} {h : ℕ} {a : ℕ → A}
    (hu : ∀ i, u (a i) ≤ h) (hv : ∀ i, v (a i) ≤ h) :
    FairPairs (reject u v) (tests h) a ↔ ¬ (Wins (u ∘ a) ∧ Wins (v ∘ a)) := by sorry
abbrev Selector (D Q : Type) := Q → (D → Q) → D
end
structure Program (D S Q : Type) (r : ℕ) where
  aut : TreeAut D S Q
  test : Q → S → (D → Q) → Bool
  correct : ∀ q a t, test q a t = true ↔ aut.edge q a t
  bound : ∀ q, aut.color q < r
instance towerDec {Y : Type} [DecidableEq Y] : (k : ℕ) → DecidableEq (Tower Y k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 =>
    let _ : DecidableEq (Tower Y k) := towerDec k
    inferInstanceAs (DecidableEq (Y × Tower Y k))
abbrev mapDec (X Y : Type) [Fintype X] [DecidableEq Y] : DecidableEq (X → Y) :=
  fun a b => decidable_of_iff (∀ x, a x = b x) ⟨fun h => funext h,congrFun⟩
set_option synthInstance.maxSize 2048 in
abbrev bankDec (M : Type) [Fintype M] [DecidableEq M] : DecidableEq (Bank M) := by
  let f : DecidableEq (FactorMemory M) := by unfold FactorMemory; infer_instance
  let a := @mapDec M _ _ f
  let b := @mapDec M _ _ a
  let c := @mapDec M _ _ b
  exact inferInstanceAs (DecidableEq (M × (M → M → M → FactorMemory M)))
instance atlasDec {Q : Type} {r : ℕ} [Fintype Q] [DecidableEq Q] : DecidableEq (Atlas Q r) :=
  let _ : DecidableEq (Bank (B Q Empty r)) := bankDec _
  inferInstanceAs (DecidableEq (_ × Fin _))
abbrev Signal (D S Q : Type) := S × Selector D Q × D
section
variable {D S Q : Type} {r : ℕ} [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] (G : Program D S Q r)
def privatePath : Choices (Signal D S Q) Q r where
  init := G.aut.start
  step q s y k := decide (G.aut.color q = k.val ∧ ∃ v, G.test q s.1 v = true ∧
    s.2.1 q v = s.2.2 ∧ y = v s.2.2)
def reader := determinize (privatePath G)
def send (q : Atlas Q r) (a : S) (f : Selector D Q) (d : D) :=
  (reader G).step q (a,f,d)
def dualAut : TreeAut D S (Atlas Q r) where
  start := (reader G).init
  color z := ((reader G).color z).val + 1
  edge z a y := ∃ f, y = send G z a f
instance selectorEnum : Fintype (Selector D Q) :=
  let g := enumerateMaps (D → Q) D
  @enumerateMaps Q _ _ g _
def dual : Program D S (Atlas Q r) (2*Depth Q Empty r+2) where
  aut := dualAut G
  test z a y := decide (∃ f, y = send G z a f)
  correct _ _ _ := decide_eq_true_iff ..
  bound z := Nat.succ_lt_succ ((reader G).color z).isLt
end
abbrev Joint (D S R Q : Type) := (R × Q) × S × (D → R) × (D → Q)
def together {D S R Q : Type} (B : TreeAut D S R) (G : TreeAut D S Q) : Board (R × Q) (Joint D S R Q) D where
  start := (B.start,G.start)
  legal x a := a.1 = x ∧ B.edge x.1 a.2.1 a.2.2.1 ∧ G.edge x.2 a.2.1 a.2.2.2
  next _ a d := (a.2.2.1 d,a.2.2.2 d)
def eitherReject {D S R Q : Type} (B : TreeAut D S R) (G : TreeAut D S Q) : Pairs (Joint D S R Q) ℕ :=
  reject (fun a => B.color a.1.1) (fun a => G.color a.1.2)
def jointReader {D S R Q : Type} {h r : ℕ} (B : Program D S R h) (G : Program D S Q r) :=
  determinize (pairChoices (restrictPairs (eitherReject B.aut G.aut) (tests (max h r))))
section
variable {D S R Q : Type} {h r : ℕ} [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype S] (B : Program D S R h) (G : Program D S Q r)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
def common :=
  let H := jointReader B G
  let L := together B.aut G.aut
  computeParity (fun x a => decide (a.1.1 = x.1 ∧ a.2 = H.color x.2) &&
      B.test x.1.1 a.1.2.1 a.1.2.2.1 && G.test x.1.2 a.1.2.1 a.1.2.2.2)
    (2*Depth (Option (↥(tests (max h r)))) Empty 4+2)
    (boardContest L H) (L.start,H.init)
def included := !(common B (dual G))
def languageEqual := included B G && included G B
end
end Effective
end Parity
namespace UPTA
open Function Relation Set Parity
variable {S Q R I : Type}
abbrev Addr := List Bool
abbrev Tree (A : Type) := Addr → A
abbrev Aut (A Q : Type) := TreeAut Bool A Q
def cone (t : Tree S) (v : Addr) : Tree S := fun u => t (u ++ v)
def Success (A : Aut S Q) (t : Tree S) (r : Tree Q) :=
  (∀ v, A.edge (r v) (t v) (fun d => r (d::v))) ∧ AllWin (A.color ∘ r)
def prof (A : Aut S Q) (t : Tree S) : Set Q :=
  {q | ∃ r, r [] = q ∧ Success A t r}
def UniqueAt (A : Aut S Q) (q : Q) :=
  ∀ ⦃t : Tree S⦄ ⦃r r' : Tree Q⦄, r [] = q → r' [] = q → Success A t r → Success A t r' → r = r'
def UAut (A : Aut S Q) := UniqueAt A A.start
def Statewise (A : Aut S Q) := ∀ q, UniqueAt A q
def Retained (A : Aut S Q) (q : Q) :=
  ∃ t r, r [] = A.start ∧ Success A t r ∧ ∃ v, r v = q
def shift {C : Type} (w : ℕ → C) (n : ℕ) := fun i => w (n+i)
abbrev Bits := ℕ → Bool
def branches (T : Set Addr) : Set Bits := {d | ∀ i, nodes d i ∈ T}
def B₀ (t : Tree Bool) := branches {v | t v = false}
def Thin (t : Tree Bool) := (B₀ t).Countable
def Live (t : Tree Bool) : Addr → Prop
  | [] => True
  | _::v => Live t v ∧ t v = false
namespace MSO
def flag (v : Addr) (u : Addr) : Bool := decide (u = v)
def ActiveSet (t x : Tree Bool) := ∀ v, x v = true → Live t v
inductive Formula : ℕ → Type
  | sub {n} (x y : Fin n) : Formula n
  | child {n} (d : Bool) (x y : Fin n) : Formula n
  | root {n} (x : Fin n) : Formula n
  | leaf {n} (x : Fin n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | neg {n} (p : Formula n) : Formula n
  | exSet {n} (p : Formula (n+1)) : Formula n
  | exNode {n} (p : Formula (n+1)) : Formula n
abbrev LetterAt (n) := Bool × (Fin n → Bool)
def addVar {n : ℕ} (a : LetterAt n × Bool) : LetterAt (n+1) :=
  (a.1.1,Fin.cases a.2 a.1.2)
def bind {n : ℕ} (t : Tree (LetterAt n)) (x : Tree Bool) : Tree (LetterAt (n+1)) :=
  fun v => addVar (t v,x v)
def Holds : {n : ℕ} → Formula n → Tree (LetterAt n) → Prop
  | _,.sub x y,t => ∀ v, (t v).2 x = true → (t v).2 y = true
  | _,.child d x y,t => ∀ v, (t v).2 x = true → (t (d::v)).2 y = true
  | _,.root x,t => (t []).2 x = true
  | _,.leaf x,t => ∀ v, (t v).2 x = true → (t v).1 = true
  | _,.conj p q,t => Holds p t ∧ Holds q t
  | _,.neg p,t => ¬Holds p t
  | _,.exSet p,t => ∃ X : Tree Bool, ActiveSet (Prod.fst ∘ t) X ∧ Holds p (bind t X)
  | _,.exNode p,t => ∃ v, Live (Prod.fst ∘ t) v ∧ Holds p (bind t (flag v))
abbrev Ranked := Tree Bool
def Leaf (t : Ranked) (v : Addr) := Live t v ∧ t v = true
def Satisfies (p : Formula 1) (t : Ranked) (v : Addr) :=
  Holds p (fun w => (t w,fun _ => flag v w))
def Chooses (p : Formula 1) :=
  ∀ t, Thin t → ∃! v, Leaf t v ∧ Satisfies p t v
theorem choice (p : Formula 1) : ¬Chooses p := by sorry
end MSO
open Parity.Effective
def grow {V : Type} (start : V) (step : V → Bool → V) : Tree V
  | [] => start
  | d::v => step (grow start step v) d
def Regular (t : Tree S) := (range (cone t)).Finite
structure Scene (S V : Type) where
  start : V
  step : V → Bool → V
  allow : V → S → Prop
def arena {V : Type} (A : Aut S Q) (G : Scene S V) : Contest (V × Q) (Q × S × (Bool → Q)) Bool where
  legal x a := a.1 = x.2 ∧ G.allow x.1 a.2.1 ∧ A.edge x.2 a.2.1 a.2.2
  next x a d := (G.step x.1 d,a.2.2 d)
  color a := A.color a.1
  result _ _ _ := none
def checkScene {V : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [Fintype V] {h : ℕ} (A : Program Bool S Q h) (G : Scene S V)
    (allowed : V → S → Bool) (q : Q) :=
  computeParity (fun x a => decide (a.1 = x.2) && allowed x.1 a.2.1 && A.test x.2 a.2.1 a.2.2)
    h (arena A.aut G) (G.start,q)
def Link (A : Aut S Q) (a : S) (d : Bool) (s : Set Q) (q k : Q) :=
  ∃ l : Bool → Q, A.edge q a l ∧ l d = k ∧ l (!d) ∈ s
def Track (A : Aut S Q) (d : Bits) (a : ℕ → S) (x : ℕ → Set Q) (q : Q) :=
  ∃ u : ℕ → Q, u 0 = q ∧ (∀ i, Link A (a i) (d i) (x i) (u i) (u (i+1))) ∧ Wins (A.color ∘ u)
def zeroTree : Tree Bool := fun _ => false
def derivative (F : Set Bits) : Set Bits :=
  {d | d ∈ F ∧ ∀ n, ∃ e ∈ F, nodes e n = nodes d n ∧ e ≠ d}
def derive (F : Set Bits) : ℕ → Set Bits
  | 0 => F
  | n+1 => derivative (derive F n)
def RankLE (t : Tree Bool) (n : ℕ) := derive (B₀ t) n = ∅
theorem erasure_exists [Finite Q] (A : Aut Bool Q) (un : Statewise A) :
    ∃ t, Regular t ∧ Thin t ∧ RankLE t (2^Nat.card Q - 1) ∧ prof A t ⊆ prof A zeroTree := by sorry
theorem separate [Finite Q] (A : Aut Bool Q) (u : UAut A) (z : ¬Lang A zeroTree) :
    ∃ t, Regular t ∧ Thin t ∧ RankLE t (2^Nat.card Q - 1) ∧ ¬Lang A t := by sorry
theorem no_separator [Finite Q] (A : Aut Bool Q) (u : UAut A)
    (c : ∀ t, Thin t → Lang A t) : Lang A zeroTree := by sorry
def history (x : Q) (f : Q → S → Q) (w : ℕ → S) : ℕ → Q :=
  Nat.rec x (fun i y => f y (w i))
structure Reader (S : Type) (L : (ℕ → S) → Prop) where
  State : Type
  [finite : Fintype State]
  [deq : DecidableEq State]
  start : State
  step : State → S → State
  color : State → ℕ
  bound : ℕ
  cap : ∀ q, color q < bound
  exactRun : ∀ w v, v 0 = start → (∀ i, v (i+1) = step (v i) (w i)) →
    (Wins (color ∘ v) ↔ L w)
attribute [instance] Reader.finite Reader.deq
namespace Reader
variable {L M : (ℕ → S) → Prop}
def relabel (A : Reader S L) (h : ∀ w, L w ↔ M w) : Reader S M :=
  { A with exactRun := fun w v a b => (A.exactRun w v a b).trans (h w) }
def neg (A : Reader S L) : Reader S (fun w => ¬L w) :=
  { A with color := fun x => A.color x + 1
           bound := A.bound+1
           cap := fun x => Nat.succ_lt_succ (A.cap x)
           exactRun := fun w v a b =>
             (Parity.Effective.flip (a := A.color ∘ v) (fun i => (A.cap (v i)).le)).trans
               (not_congr (A.exactRun w v a b)) }
def compile [Fintype Q] [DecidableEq Q] {n : ℕ} (F : Choices S Q n)
    (e : ∀ w, Admits F w ↔ L w) : Reader S L where
  State := Atlas Q n
  start := (determinize F).init
  step := (determinize F).step
  color u := ((determinize F).color u).val
  bound := 2*Depth Q Empty n+1
  cap u := ((determinize F).color u).isLt
  exactRun w v a b := (scans_iff _ w v a b).symm.trans ((determinize_iff _ _).trans (e w))
def both (A : Reader S L) (B : Reader S M) : Reader S (fun w => L w ∧ M w) := by
  let T := A.State × B.State
  let p := fun x : T => A.color x.1
  let q := fun x : T => B.color x.2
  let b := max A.bound B.bound
  let U := pairChoices (restrictPairs (reject p q) (tests b))
  let D := determinize U
  let init := ((A.start,B.start),D.init)
  let step := fun (x : T × _) (a : S) =>
    ((A.step x.1.1 a,B.step x.1.2 a),D.step x.2 x.1)
  refine ⟨T × Atlas (Option (↥(tests b))) 4,init,step,fun x => (D.color x.2).val+1,
    2*Depth (Option (↥(tests b))) Empty 4+2,fun x => Nat.succ_lt_succ (D.color x.2).isLt,?_⟩
  intro w v start path
  let u := Prod.fst ∘ v
  let z := Prod.snd ∘ v
  have r : Scans D u ↔ ¬ (Wins (p ∘ u) ∧ Wins (q ∘ u)) := by
    unfold D U
    rw [determinize_iff,pairs_iff,← reject_iff (u := p) (v := q) (a := u) (h := b)
      (fun i => (A.cap (u i).1).le.trans (le_max_left ..))
      (fun i => (B.cap (u i).2).le.trans (le_max_right ..))]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,m,h⟩ => ⟨⟨i,m⟩,h⟩⟩
  have a := A.exactRun w (Prod.fst ∘ u) (congrArg (fun x => x.1.1) start)
    (fun i => congrArg (fun x => x.1.1) (path i))
  have c := B.exactRun w (Prod.snd ∘ u) (congrArg (fun x => x.1.2) start)
    (fun i => congrArg (fun x => x.1.2) (path i))
  have s := scans_iff D u z (congrArg Prod.snd start) (fun i => congrArg Prod.snd (path i))
  exact (Parity.Effective.flip (a := fun i => (D.color (z i)).val) (fun _ => (D.color _).isLt.le)).trans
    ((not_congr (s.symm.trans r)).trans (not_not.trans (and_congr a c)))
theorem win_const {p : ℕ → ℕ} (k n : ℕ) (h : ∀ j ≥ n, p j = k) : Wins p ↔ k % 2 = 0 := by
  have peak : Peak p k := ⟨⟨n,fun j e => (h j e).le⟩,fun i => ⟨max n i,le_max_right ..,h _ (le_max_left ..)⟩⟩
  exact ⟨fun ⟨_,e,g⟩ => peak_unique g peak ▸ e,fun a => ⟨k,a,peak⟩⟩
def initial (f : S → Bool) : Reader S (fun w => f (w 0) = true) where
  State := Option Bool
  start := none
  step x s := some (x.getD (f s))
  color x := if x = some true then 0 else 1
  bound := 2
  cap _ := by split <;> decide
  exactRun w v init path := by
    have eq (i) : v (i+1) = some (f (w 0)) := by
      induction i with
      | zero => rw [path,init];rfl
      | succ i ih => rw [path,ih];rfl
    apply (win_const (if f (w 0) then 0 else 1) 1 ?_).trans
    · cases f (w 0) <;> decide
    rintro (_|i) h
    · omega
    simp [eq]
def always (S : Type) : Reader S (fun _ => True) :=
  (initial (fun _ => true)).relabel (by simp)
def every (l : List I) {P : I → (ℕ → S) → Prop} (A : ∀ i, Reader S (P i)) :
    Reader S (fun w => ∀ i ∈ l, P i w) :=
  match l with
  | [] => (always S).relabel (by simp)
  | i::is => ((A i).both (every is A)).relabel (by simp)
def anyOf (l : List I) {P : I → (ℕ → S) → Prop} (A : ∀ i, Reader S (P i)) :
    Reader S (fun w => ∃ i ∈ l, P i w) :=
  (every l (P := fun i w => ¬P i w) (fun i => (A i).neg)).neg.relabel (by simp)
def project [Fintype I] {P : (ℕ → S × I) → Prop} (A : Reader (S × I) P)
    (legal : S → I → Bool) :
    Reader S (fun w => ∃ s : ℕ → I, (∀ i, legal (w i) (s i) = true) ∧ P (fun i => (w i,s i))) := by
  let F : Choices S A.State A.bound :=
    ⟨A.start,fun q a r k => decide (A.color q = k.val ∧
      ∃ i, legal a i = true ∧ r = A.step q (a,i))⟩
  apply compile F
  intro w
  constructor
  · rintro ⟨v,c,e,h,g⟩
    simp only [F,decide_eq_true_eq] at h
    choose eq s le st using h
    exact ⟨s,le,(A.exactRun _ v e st).mp (by simpa only [comp_def,eq] using g)⟩
  rintro ⟨s,le,p⟩
  let v := history A.start A.step (fun i => (w i,s i))
  exact ⟨v,fun i => ⟨_,A.cap (v i)⟩,rfl,fun i => decide_eq_true ⟨rfl,s i,le i,rfl⟩,
    (A.exactRun _ v rfl (fun _ => rfl)).mpr p⟩
def nondet [Fintype Q] [DecidableEq Q] (init : Q) (step : Q → S → Q → Bool)
    (color : Q → ℕ) (n : ℕ) (bound : ∀ q, color q < n) :
    Reader S (fun w => ∃ v : ℕ → Q, v 0 = init ∧
      (∀ i, step (v i) (w i) (v (i+1)) = true) ∧ Wins (color ∘ v)) := by
  let F : Choices S Q n := ⟨init,fun q s r c => decide (color q = c.val) && step q s r⟩
  apply compile F
  intro w
  constructor
  · rintro ⟨u,c,e,h,g⟩
    simp only [F,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨u,e,fun i => (h i).2,by simpa only [comp_def,fun i => (h i).1] using g⟩
  rintro ⟨u,e,h,g⟩
  exact ⟨u,fun i => ⟨_,bound (u i)⟩,e,fun i => by simp [F,h],g⟩
def somewhere (A : Reader S L) : Reader S (fun w => ∃ i, L (shift w i)) := by
  let col : Option A.State → ℕ := fun x => match x with
    | none => 1
    | some q => A.color q
  let step := fun (x : Option A.State) (s : S) (y : Option A.State) =>
    decide ((x = none ∧ y = none) ∨ y = some (A.step (x.getD A.start) s))
  let F := nondet none step col (A.bound+2) (by
    rintro (_|q)
    · exact Nat.succ_lt_succ (Nat.succ_pos _)
    exact (A.cap q).trans (by omega))
  apply F.relabel
  intro w
  simp only [step,decide_eq_true_eq]
  constructor
  · rintro ⟨v,ini,h,g⟩
    have hn : ∃ n, v (n+1) ≠ none := by
      by_contra no
      push Not at no
      have : 1 % 2 = 0 := (win_const (p := col ∘ v) 1 1 (by
        rintro (_|i) hi;omega
        rw [comp_apply,no])).mp g
      contradiction
    classical
    let n := Nat.find hn
    let u := history A.start A.step (shift w n)
    have start : v n = none := by
      cases e : n with
      | zero => exact ini
      | succ j => exact not_not.mp (Nat.find_min hn (m := j) (by change j < n;omega))
    have run (i) : v (n+i+1) = some (u (i+1)) := by
      induction i with
      | zero =>
        have e := (h n).resolve_left (fun k => Nat.find_spec hn k.2)
        rw [start] at e
        exact e
      | succ j ih =>
        have e := h (n+j+1)
        rw [ih] at e
        exact e.resolve_left (fun k => by cases k.1)
    refine ⟨n,(A.exactRun _ u rfl (fun _ => rfl)).mp ?_⟩
    have a : Wins (fun i => A.color (u (i+1))) := by
      apply (wins_tail (p := col ∘ v) (n+1) ?_).mp g
      intro i hi
      have t := run (i-(n+1))
      rw [show n+(i-(n+1))+1 = i by omega] at t
      rw [comp_apply,t]
    exact (wins_tail (q := fun i => A.color (u (i+1))) 1
      (fun i hi => by rw [Nat.sub_add_cancel hi];rfl)).mpr a
  rintro ⟨n,h⟩
  let u := history A.start A.step (shift w n)
  let v := fun i => if i ≤ n then none else some (u (i-n))
  refine ⟨v,by simp [v],fun i => ?_,?_⟩
  · rcases lt_trichotomy i n with lt|rfl|gt
    · exact Or.inl ⟨ite_eq_left lt.le,ite_eq_left lt⟩
    · right; simp only [v,ite_eq_left le_rfl,ite_eq_right (Nat.not_succ_le_self _),
        Nat.add_sub_cancel_left];rfl
    right
    have e : u (i+1-n) = A.step (u (i-n)) (w i) := by
      rw [show i+1-n = i-n+1 by omega]
      change A.step (u (i-n)) (w (n+(i-n))) = _
      rw [Nat.add_sub_of_le gt.le]
    simp only [v,ite_eq_right (by omega : ¬i+1 ≤ n),ite_eq_right (by omega : ¬i ≤ n),e]
    rfl
  have ok := (A.exactRun (shift w n) u rfl (fun _ => rfl)).mpr h
  have a : Wins (fun i => A.color (u (i+1))) := (wins_tail (p := A.color ∘ u) 1
      (fun i hi => by rw [Nat.sub_add_cancel hi];rfl)).mp ok
  apply (wins_tail (q := fun i => A.color (u (i+1))) (n+1) ?_).mpr a
  intro i hi
  simp only [comp_apply,v,ite_eq_right (by omega : ¬i ≤ n),show i-(n+1)+1 = i-n by omega]
  rfl
end Reader
structure Enumeration (X : Type) where
  items : List X
  full : ∀ x, x ∈ items
def allBits [DecidableEq Q] : List Q → List (Q → Bool)
  | [] => [fun _ => false]
  | q::l => (allBits l).flatMap fun f => [update f q false, update f q true]
theorem allBits_complete [DecidableEq Q] (l : List Q) (f : Q → Bool) :
    ∃ g ∈ allBits l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [allBits],by simp⟩
  | cons q l ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨update g q (f q),List.mem_flatMap.mpr ⟨g,hg,by cases f q <;> simp⟩,?_⟩
    intro i hi; by_cases h : i = q
    · subst i; simp
    rw [update_of_ne h]; exact e i ((List.mem_cons.mp hi).resolve_left h)
def Enumeration.bits [DecidableEq Q] (e : Enumeration Q) : Enumeration (Q → Bool) :=
  ⟨allBits e.items,fun f => by
    obtain ⟨g,h,t⟩ := allBits_complete e.items f
    exact (show g = f from funext fun i => t i (e.full i)) ▸ h⟩
def Enumeration.prod (x : Enumeration S) (y : Enumeration Q) : Enumeration (S × Q) :=
  ⟨x.items.flatMap (fun i => y.items.map (fun j => (i,j))),fun z =>
    List.mem_flatMap.mpr ⟨_,x.full z.1,List.mem_map.mpr ⟨_,y.full z.2,rfl⟩⟩⟩
def Enumeration.fin (n) : Enumeration (Fin n) := ⟨List.finRange n,by simp⟩
abbrev Mask (Q : Type) := Q → Bool
abbrev Label (Q : Type) := Mask Q → Bool
def decode (x : Mask Q) : Set Q := {q | x q = true}
def accepts (D : Label Q) : Set (Set Q) := {p | ∃ x, decode x = p ∧ D x = true}
open Classical in
noncomputable def encode (p : Set Q) : Mask Q := fun q => decide (q ∈ p)
@[simp] theorem decode_encode (p : Set Q) : decode (encode p) = p := by classical; ext q; simp [decode,encode]
theorem decode_inj : Injective (decode (Q := Q)) := by
  intro x y e; exact funext fun q => Bool.eq_iff_iff.mpr (show q ∈ decode x ↔ q ∈ decode y by rw [e])
@[simp] theorem accepts_decode (D : Label Q) (x : Mask Q) :
    decode x ∈ accepts D ↔ D x = true :=
  ⟨fun ⟨_,e,h⟩ => decode_inj e ▸ h,fun h => ⟨x,rfl,h⟩⟩
abbrev Bar (S Q : Type) := Label Q × S × Bool × Label Q
abbrev Annotated (S Q : Type) := Bar S Q × Mask Q
def along (A : Aut S Q) (w : ℕ → Bar S Q) (x : ℕ → Set Q) : Set Q :=
  {q | Track A (fun i => (w i).2.2.1) (fun i => (w i).2.1) x q}
def Safe (A : Aut S Q) (w : ℕ → Bar S Q) :=
  ∀ x : ℕ → Set Q, (∀ i, x i ∈ accepts (w i).2.2.2) → along A w x ∈ accepts (w 0).1
def Suffix (A : Aut S Q) (w : ℕ → Bar S Q) := ∀ n, Safe A (shift w n)
def symbolAt (A : Aut S Q) (v : ℕ → Annotated S Q) :=
  along A (Prod.fst ∘ v) (fun i => decode (v i).2)
section
variable [Fintype Q] [DecidableEq Q] {h : ℕ}
def stateTest (A : Program Bool S Q h) (q : Q) :
    Reader (Annotated S Q) (fun v => q ∈ symbolAt A.aut v) := by
  let step := fun p (a : Annotated S Q) t =>
    decide (∃ l : Bool → Q, A.test p a.1.2.1 l = true ∧ l a.1.2.2.1 = t ∧ a.2 (l (!a.1.2.2.1)) = true)
  apply (Reader.nondet q step A.aut.color h A.bound).relabel
  intro v; simp only [step,decide_eq_true_eq,A.correct]; rfl
def exactTest (A : Program Bool S Q h) (e : Enumeration Q) (x : Mask Q) :
    Reader (Annotated S Q) (fun v => symbolAt A.aut v = decode x) := by
  let test (q : Q) : Reader (Annotated S Q)
      (fun v => (q ∈ symbolAt A.aut v ↔ x q = true)) :=
    if a : x q = true then (stateTest A q).relabel (by simp [a])
    else (stateTest A q).neg.relabel (by simp [a])
  apply (Reader.every e.items test).relabel
  intro v; exact ⟨fun g => Set.ext (fun q => g q (e.full q)),fun g q _ => by rw [g];rfl⟩
def unsafeTest (A : Program Bool S Q h) (e : Enumeration Q) :
    Reader (Bar S Q) (fun w => ¬Safe A.aut w) := by
  let C (x : Mask Q) := (exactTest A e x).both
    (Reader.initial (fun v : Annotated S Q => !(v.1.1 x)))
  let D := Reader.anyOf e.bits.items (P := fun x v =>
    symbolAt A.aut v = decode x ∧ (!((v 0).1.1 x)) = true) C
  apply (D.project (fun a s => a.2.2.2 s)).relabel
  intro w
  constructor
  · rintro ⟨s,legal,x,_,eq,neg⟩ safe
    have h := safe (fun i => decode (s i)) (fun i => (accepts_decode ..).mpr (legal i))
    change along A.aut w (fun i => decode (s i)) = decode x at eq
    rw [eq,accepts_decode] at h
    exact Bool.false_ne_true ((Bool.not_eq_true' _).mp neg |>.symm.trans h)
  intro no
  unfold Safe at no
  push Not at no
  obtain ⟨x,leg,fail⟩ := no
  let s := encode ∘ x
  let y := encode (along A.aut w x)
  have eq : decode ∘ s = x := funext fun i => decode_encode (x i)
  refine ⟨s,fun i => (accepts_decode ..).mp (by rw [show decode (s i) = x i from congrFun eq i]; exact leg i),
    y,e.bits.full y,?_,?_⟩
  · change along A.aut w (decode ∘ s) = decode y
    rw [eq,decode_encode]
  change (!((w 0).1 y)) = true
  simp only [Bool.not_eq_true',← Bool.not_eq_true,← accepts_decode,y,decode_encode]
  exact fail
def suffixTest (A : Program Bool S Q h) (e : Enumeration Q) :
    Reader (Bar S Q) (Suffix A.aut) :=
  (unsafeTest A e).somewhere.neg.relabel (by simp [Suffix])
end
structure Plan (S Q I : Type) where
  start : Q
  legal : Q → S → (Bool → Q) → Bool
  emit : Q → S → (Bool → Q) → Bool → I
def Plan.machine {L : (ℕ → I) → Prop} (P : Plan S Q I) (M : Reader I L) :
    Program Bool S (Q × M.State) M.bound where
  aut := ⟨(P.start,M.start),fun p => M.color p.2,fun p a l =>
    P.legal p.1 a (Prod.fst ∘ l) = true ∧
    ∀ d, (l d).2 = M.step p.2 (P.emit p.1 a (Prod.fst ∘ l) d)⟩
  test p a l := P.legal p.1 a (Prod.fst ∘ l) && decide
    (∀ d, (l d).2 = M.step p.2 (P.emit p.1 a (Prod.fst ∘ l) d))
  correct _ _ _ := by simp
  bound p := M.cap p.2
abbrev Table (S Q : Type) := (Label Q × S × Label Q × Label Q) → Bool
def candidate (D : Label Q) (T : Table S Q) : Plan S (Label Q) (Bar S Q) where
  start := D
  legal x a l := T (x,a,l false,l true)
  emit x a l d := (x,a,d,l (!d))
abbrev Language (S : Type) := Set (Tree S)
def Unamb (L : Language S) :=
  ∃ (Q : Type) (_ : Finite Q) (A : Aut S Q), UAut A ∧ Lang A = L
def parityReader [Fintype Q] [DecidableEq Q] (c : Q → ℕ) (n) (cap : ∀ q, c q < n) :
    Reader Q (fun w => Wins (c ∘ w)) where
  State := Fin (n+1)
  start := 0
  step _ a := ⟨c a,(cap a).trans (Nat.lt_succ_self _)⟩
  color := Fin.val
  bound := n+1
  cap q := q.isLt
  exactRun w u _ step := by
    apply wins_tail 1
    rintro (_|i) hi
    · omega
    simp only [comp_apply,step,Nat.add_sub_cancel]
def intersectPlan {h k} (A : Program Bool S Q h) (B : Program Bool S R k) :
    Plan S (Q × R) (Q × R) where
  start := (A.aut.start,B.aut.start)
  legal p a l := A.test p.1 a (Prod.fst ∘ l) && B.test p.2 a (Prod.snd ∘ l)
  emit p _ _ _ := p
def JointWin (A : Aut S Q) (B : Aut S R) (w : ℕ → Q × R) :=
  Wins ((A.color ∘ Prod.fst) ∘ w) ∧ Wins ((B.color ∘ Prod.snd) ∘ w)
def jointTest [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] {h k}
    (A : Program Bool S Q h) (B : Program Bool S R k) : Reader (Q × R) (JointWin A.aut B.aut) :=
  (parityReader (A.aut.color ∘ Prod.fst) h (fun p => A.bound p.1)).both
    (parityReader (B.aut.color ∘ Prod.snd) k (fun p => B.bound p.2))
abbrev Twin (S Q : Type) := S × Q × Q
def twins [DecidableEq Q] {h} (A : Program Bool S Q h) :
    Plan (Twin S Q) (Q × Q) (Q × Q) :=
  ⟨(A.aut.start,A.aut.start),fun p a l =>
    decide (p = a.2) && (intersectPlan A A).legal p a.1 l,fun p _ _ _ => p⟩
def twinsAgree (S Q : Type) [DecidableEq Q] : Program Bool (Twin S Q) Unit 1 :=
  ⟨⟨(),fun _ => 0,fun _ a _ => a.2.1 = a.2.2⟩,fun _ a _ => decide (a.2.1 = a.2.2),
    fun _ _ _ => decide_eq_true_iff ..,fun _ => Nat.lt_succ_self _⟩
def checkUnique [Fintype Q] [DecidableEq Q] {h : ℕ} (A : Program Bool S Q h) [Fintype S] :=
  included ((twins A).machine (jointTest A A)) (twinsAgree S Q)
def firstPassing {X : Type*} (test : X → Bool) : List X → Option X
  | [] => none
  | x::l => if test x then some x else firstPassing test l
abbrev Design (S Q : Type) := Label Q × Table S Q
set_option synthInstance.maxSize 4096 in
def designs [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (s : Enumeration S) (e : Enumeration Q) : Enumeration (Design S Q) :=
  let l := e.bits.bits
  l.prod (l.prod (s.prod (l.prod l))).bits
section
variable [Fintype Q] [DecidableEq Q] {h : ℕ} (A : Program Bool S Q h) (e : Enumeration Q)
def buildDesign (x : Design S Q) :=
  (candidate x.1 x.2).machine (suffixTest A e)
variable [Fintype S] [DecidableEq S] (s : Enumeration S)
def certify (x : Design S Q) :=
  checkUnique (buildDesign A e x) && languageEqual (buildDesign A e x) A
def search :=
  (firstPassing (certify A e) (designs s e).items).map (buildDesign A e)
theorem decision :
    ((search A e s).isSome = true ↔ Unamb (Lang A.aut)) ∧
    (∀ U, search A e s = some U → UAut U.aut ∧ Lang U.aut = Lang A.aut) := by sorry
end
structure Input (m n : ℕ) where
  start : Fin n
  color : Fin n → ℕ
  row : Fin n → Fin m → Fin n → Fin n → Bool
def Input.program {m n} (B : Input m n) :
    Program Bool (Fin m) (Fin n) (Finset.univ.sup B.color + 1) where
  aut := ⟨B.start,B.color,fun q a l => B.row q a (l false) (l true) = true⟩
  test q a l := B.row q a (l false) (l true)
  correct _ _ _ := Iff.rfl
  bound q := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q))
def solve {m n} (B : Input m n) := search B.program (.fin n) (.fin m)
theorem recognizability {m n} (B : Input m n) :
    ((solve B).isSome = true ↔ Unamb (Lang B.program.aut)) ∧
    (∀ U, solve B = some U → UAut U.aut ∧ Lang U.aut = Lang B.program.aut) := by sorry
structure Generator (S : Type) where
  V : Type
  [finite : Fintype V]
  start : V
  step : V → Bool → V
  out : V → S
attribute [instance] Generator.finite
namespace Generator
def tree (G : Generator S) := G.out ∘ grow G.start G.step
def scene (G : Generator S) : Scene S G.V := ⟨G.start,G.step,fun v a => a = G.out v⟩
def test (G : Generator S) [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {n}
    (A : Program Bool S Q n) (q : Q) :=
  checkScene A G.scene (fun v a => decide (a = G.out v)) q
def uniform (a : S) : Generator S := ⟨Unit,(),fun _ _ => (),fun _ => a⟩
def binary (g : Bool → Generator Bool) : Generator Bool where
  V := Option (Σ d, (g d).V)
  start := none
  step q d := match q with
    | none => some ⟨d,(g d).start⟩
    | some ⟨b,v⟩ => some ⟨b,(g b).step v d⟩
  out q := match q with
    | none => false
    | some ⟨b,v⟩ => (g b).out v
abbrev Token := Bool × Generator Bool
def residue (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def circular (n) (w : Fin (n+1) → Token) : Generator Bool where
  V := Fin (n+1) ⊕ (Σ i, (w i).2.V)
  start := .inl (residue n 0)
  step q d := match q with
    | .inl i => if d = (w i).1 then .inl (residue n (i.val+1))
      else .inr ⟨i,(w i).2.start⟩
    | .inr ⟨i,v⟩ => .inr ⟨i,(w i).2.step v d⟩
  out q := match q with
    | .inl _ => false
    | .inr ⟨i,v⟩ => (w i).2.out v
end Generator
section
open Parity.Effective Generator
def tuples {X : Type*} (l : List X) : (n : ℕ) → List (Fin n → X)
  | 0 => [Fin.elim0]
  | n+1 => l.flatMap fun x => (tuples l n).map (fun y => Fin.cases x y)
def twoGens (x y : Generator Bool) (d : Bool) := if d then y else x
abbrev Gens := List (Generator Bool)
def tokens (l : Gens) : List Token := l.flatMap (fun x => [(false,x),(true,x)])
def expand (k : ℕ) (l : Gens) : Gens :=
  l ++ l.flatMap (fun x => l.map (fun y => binary (twoGens x y))) ++
    (List.range k).flatMap fun n => (tuples (tokens l) (n+1)).map (circular n)
def layers (k : ℕ) : ℕ → Gens
  | 0 => [uniform true]
  | n+1 => expand k (layers k n)
def locateGenerator (n) (test : Generator Bool → Bool)
    (h : ∃ k, (firstPassing test (layers k n)).isSome = true) : Generator Bool :=
  (firstPassing test (layers (Nat.find h) n)).get (Nat.find_spec h)
theorem trimmed_statewise {B : Aut S R} (un : UAut B) (all : ∀ q, Retained B q) :
    Statewise B := by sorry
variable [Fintype Q] [DecidableEq Q] {h} (A : Program Bool Bool Q h)
def erased (g : Generator Bool) :=
  decide (∀ q, g.test A q = true → (uniform false).test A q = true)
theorem termination (u : Statewise A.aut) :
    ∃ k, (firstPassing (erased A) (layers k (2^Fintype.card Q-1))).isSome = true := by sorry
def erase (u : Statewise A.aut) := locateGenerator _ _ (termination A u)
theorem erasure (u : Statewise A.aut) :
    let t := (erase A u).tree
    Regular t ∧ Thin t ∧ RankLE t (2^Fintype.card Q-1) ∧ prof A.aut t ⊆ prof A.aut zeroTree := by sorry
def eraseTrimmed (u : UAut A.aut) (all : ∀ q, Retained A.aut q) :=
  erase A (trimmed_statewise u all)
theorem trimmed_erasure (u : UAut A.aut) (all : ∀ q, Retained A.aut q) :
    let t := (eraseTrimmed A u all).tree
    Regular t ∧ Thin t ∧ RankLE t (2^Fintype.card Q-1) ∧ prof A.aut t ⊆ prof A.aut zeroTree := by sorry
end
structure Output (m : ℕ) where
  State : Type
  [finite : Fintype State]
  [deq : DecidableEq State]
  ceiling : ℕ
  machine : Program Bool (Fin m) State ceiling
attribute [instance] Output.finite Output.deq
def functional {m n : ℕ} (B : Input m n) :=
  decide (∀ q a x y u v, B.row q a x y = true → B.row q a u v = true → x = u ∧ y = v)
theorem deterministic {m n : ℕ} (B : Input m n) (h : functional B = true) : Statewise B.program.aut := by sorry
def present {m n : ℕ} (B : Input m n) : Option (Output m) :=
  if functional B then some ⟨_,_,B.program⟩ else (solve B).map fun A => ⟨_,_,A⟩
theorem present_iff {m n : ℕ} (B : Input m n) :
    ((present B).isSome = true ↔ Unamb (Lang B.program.aut)) ∧
    ∀ U, present B = some U → UAut U.machine.aut ∧ Lang U.machine.aut = Lang B.program.aut := by sorry
end UPTA
