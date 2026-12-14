import InfinitaryCombinatorics.PCF.ExtensionColours
import InfinitaryCombinatorics.PCF.Covering
import InfinitaryCombinatorics.Forcing.ChainCondition

/-!
# Linking a ranked preorder by small screens

A direct combinatorial form of Abraham–Magidor, Cardinal Arithmetic,
Lemma 8.25 and Corollary 8.27. Instead of isomorphisms between
elementary submodels, compare enumerated rows of conditions closed
under two operations. Only their order and rank diagrams are used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
universe u
variable {X T I : Type u} [Preorder X] [LinearOrder I] {r : X → I} {μ θ : Cardinal.{u}}

/-- Stronger conditions are smaller. A screen at rank i
separates x from every incompatible strictly earlier condition. -/
def Screen (r : X → I) (x : X) (i : I) (P : Set X) : Prop :=
  ∀ z, r z < i → ¬ Compatible x z → ∃ a ∈ P, x ≤ a ∧ r a < i ∧ ¬ Compatible a z

/-- The row may enumerate the same condition more than once. -/
structure LinkRow (r : X → I) (f : T → X) : Prop where
  screens : ∀ i j, Screen r (f i) (r (f j)) (range f)
  lower : ∀ i j, Compatible (f i) (f j) →
    ∃ k, f k ≤ f i ∧ f k ≤ f j ∧ r (f k) ≤ max (r (f i)) (r (f j))

variable [WellFoundedLT I] {f g : T → X}

private theorem lower_conflict (hf : LinkRow r f) (hg : LinkRow r g)
    (he : ∀ i j, f i ≤ f j ↔ g i ≤ g j)
    (hr : ∀ i j, r (f i) < r (f j) ↔ r (g i) < r (g j))
    (hs : ∀ i j, r (f i) = r (g j) → r (f i) = r (g i) ∧ r (f j) = r (g j))
    (p : T) (hlt : r (g p) < r (f p)) (hbad : ¬ Compatible (f p) (g p)) :
    ∃ k, r (f k) < r (f p) ∧ ¬ Compatible (f k) (g k) := by
  obtain ⟨_,⟨j,hj,rfl⟩,hmin⟩ := wellFounded_lt.has_min
    {a | ∃ j, r (g p) < r (f j) ∧ r (f j) = a} ⟨_,p,hlt,rfl⟩
  have hle : r (f j) ≤ r (f p) := le_of_not_gt (hmin _ ⟨p,hlt,rfl⟩)
  obtain ⟨_,⟨a,rfl⟩,hpa,haj,had⟩ := hf.screens p j _ hj hbad
  have ha : r (f a) < r (g p) := by
    rcases lt_trichotomy (r (f a)) (r (g p)) with h|h|h
    · exact h
    · exact (hlt.ne (hs _ _ h).2.symm).elim
    · exact (hmin _ ⟨a,h,rfl⟩ haj).elim
  obtain ⟨_,⟨b,rfl⟩,hpb,hbp,hbd⟩ := hg.screens p p _ ha
    (fun ⟨u,h₁,h₂⟩ => had ⟨u,h₂,h₁⟩)
  obtain ⟨k,hka,hkb,hk⟩ := hf.lower a b ⟨f p,hpa,(he _ _).mpr hpb⟩
  refine ⟨k,hk.trans_lt (max_lt (haj.trans_le hle) ((hr _ _).mpr hbp)),?_⟩
  rintro ⟨u,huf,hug⟩
  exact hbd ⟨u,hug.trans ((he _ _).mp hkb),huf.trans hka⟩

/-- A least incompatible pair cannot have equal ranks by local linking,
or distinct ranks by taking one projection in each direction. -/
theorem LinkRow.compatible (hf : LinkRow r f) (hg : LinkRow r g)
    (he : ∀ i j, f i ≤ f j ↔ g i ≤ g j)
    (hr : ∀ i j, r (f i) < r (f j) ↔ r (g i) < r (g j))
    (hs : ∀ i j, r (f i) = r (g j) → r (f i) = r (g i) ∧ r (f j) = r (g j))
    (hlink : ∀ i, r (f i) = r (g i) → Compatible (f i) (g i))
    (i : T) : Compatible (f i) (g i) := by
  by_contra hn
  obtain ⟨_,⟨p,hbad,rfl⟩,hmin⟩ := wellFounded_lt.has_min
    {a | ∃ j, ¬ Compatible (f j) (g j) ∧ r (f j) = a} ⟨_,i,hn,rfl⟩
  rcases lt_trichotomy (r (f p)) (r (g p)) with h|h|h
  · obtain ⟨k,hk,hb⟩ := lower_conflict hg hf (fun i j => (he i j).symm)
      (fun i j => (hr i j).symm)
      (fun i j heq => ⟨(hs j i heq.symm).2.symm,(hs j i heq.symm).1.symm⟩)
      p h (fun ⟨u,h₁,h₂⟩ => hbad ⟨u,h₂,h₁⟩)
    exact hmin _ ⟨k,fun ⟨u,h₁,h₂⟩ => hb ⟨u,h₂,h₁⟩,rfl⟩ ((hr _ _).mpr hk)
  · exact hbad (hlink p h)
  · obtain ⟨k,hk,hb⟩ := lower_conflict hf hg he hr hs p h hbad
    exact hmin _ ⟨k,hb,rfl⟩ hk

omit [Preorder X] in
/-- Close a small set under a binary rule with small (possibly empty) outputs. -/
theorem small_binary_closure (ht : ℵ₀ ≤ θ) {S : Set X} (hs : #S ≤ θ)
    (W : X → X → Set X) (hw : ∀ x y, #(W x y) ≤ θ) :
    ∃ H : Set X, S ⊆ H ∧ #H ≤ θ ∧ ∀ x ∈ H, ∀ y ∈ H, W x y ⊆ H := by
  let step (U : Set X) := U ∪ ⋃ q : U × U, W q.1.val q.2.val
  let F : ℕ → Set X := Nat.rec S (fun _ U => step U)
  have hm : Monotone F := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have h : ∀ n, #↥(F n) ≤ θ := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have hprod : #(↥(F n) × ↥(F n)) ≤ θ := by
        simp only [mk_prod,lift_id]
        exact (mul_le_mul' ih ih).trans_eq (mul_eq_self ht)
      change #(step (F n)) ≤ θ
      refine (mk_union_le _ _).trans ((add_le_add ih ?_).trans_eq (add_eq_self ht))
      rw [← sUnion_range]
      apply sUnion_size ht (mk_range_le.trans hprod)
      rintro _ ⟨p,rfl⟩
      exact hw _ _
  refine ⟨⋃ n, F n, subset_iUnion F 0,?_,?_⟩
  · rw [← sUnion_range]
    apply sUnion_size ht ((le_aleph0_iff_set_countable.mpr (countable_range F)).trans ht)
    rintro _ ⟨n,rfl⟩
    exact h n
  intro x hx y hy z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨max i j + 1,Or.inr (mem_iUnion.mpr
    ⟨(⟨x,hm (le_max_left _ _) hi⟩,⟨y,hm (le_max_right _ _) hj⟩),hz⟩)⟩

omit [WellFoundedLT I] in
theorem link_row_exists (ht : ℵ₀ ≤ θ)
    (hp : ∀ x y, ∃ P : Set X, #P ≤ θ ∧ Screen r x (r y) P)
    (hl : ∀ x y, Compatible x y → ∃ z, z ≤ x ∧ z ≤ y ∧ r z ≤ max (r x) (r y))
    (x : X) : ∃ f : Point θ → X, LinkRow r f ∧ ∃ i, f i = x := by
  choose P hP he using hp
  have step (a b) : ∃ p, Compatible a b → p ≤ a ∧ p ≤ b ∧ r p ≤ max (r a) (r b) := by
    by_cases h : Compatible a b
    · obtain ⟨p,hp⟩ := hl a b h
      exact ⟨p,fun _ => hp⟩
    exact ⟨x,fun he => (h he).elim⟩
  choose p hs using step
  have h1 (a : X) : #({a} : Set X) ≤ θ := by rw [mk_singleton]; exact one_le_aleph0.trans ht
  obtain ⟨H,hH,hsize,hc⟩ := small_binary_closure ht (h1 x) (fun a b => P a b ∪ {p a b})
    (fun a b => (mk_union_le _ _).trans
      ((add_le_add (hP a b) (h1 _)).trans_eq (add_eq_self ht)))
  have hx : x ∈ H := hH (mem_singleton _)
  letI : Nonempty H := ⟨⟨x,hx⟩⟩
  obtain ⟨e⟩ : Nonempty (H ↪ Point θ) := hsize.trans_eq (mk_ord_toType _).symm
  let f : Point θ → X := Subtype.val ∘ Function.invFun e
  have hfin (i) : f i ∈ H := (Function.invFun e i).property
  have hget (z) (hz : z ∈ H) : ∃ i, f i = z :=
    ⟨e ⟨z,hz⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨z,hz⟩)⟩
  refine ⟨f,⟨?_,?_⟩,hget _ hx⟩
  · intro i j z hlt hd
    obtain ⟨a,ha,he'⟩ := he (f i) (f j) z hlt hd
    exact ⟨a,hget _ (hc _ (hfin i) _ (hfin j) (Or.inl ha)),he'⟩
  · intro i j hij
    obtain ⟨k,hk⟩ := hget _ (hc _ (hfin i) _ (hfin j) (Or.inr (mem_singleton _)))
    exact ⟨k,hk.symm ▸ hs _ _ hij⟩

/-- Local link colourings and small screens give a single global colouring. -/
theorem ranked_links (ht : ℵ₀ ≤ θ) (hm : ℵ₀ ≤ μ) (hpow : μ ^ θ = μ) (hi : #I ≤ 2 ^ μ)
    (hp : ∀ x y, ∃ P : Set X, #P ≤ θ ∧ Screen r x (r y) P)
    (hl : ∀ x y, Compatible x y → ∃ z, z ≤ x ∧ z ≤ y ∧ r z ≤ max (r x) (r y))
    (paint : X → Point μ)
    (hpaint : ∀ x y, r x = r y → paint x = paint y → Compatible x y) :
    ∃ c : X → Point μ, ∀ x y, c x = c y → Compatible x y := by
  choose f hf i hi' using link_row_exists ht hp hl
  obtain ⟨w,hw⟩ := common_value_colours hm hpow hi
  have hθ : θ ≤ μ := (cantor θ).le.trans
    ((power_le_power_right ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hm)).trans_eq hpow)
  let Diag := Set (Point θ × Point θ)
  let Key := Point μ × (Point θ → Point μ) × Diag × Diag × Point θ
  have hd : #Diag ≤ μ := by
    rw [mk_set,mk_prod,lift_id,mk_ord_toType,mul_eq_self ht]
    exact (power_le_power_right ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hm)).trans_eq hpow
  have hb : #Key ≤ #(Point μ) := by
    have hmul {a b : Cardinal.{u}} (ha : a ≤ μ) (hb : b ≤ μ) :=
      (mul_le_mul' ha hb).trans_eq (mul_eq_self hm)
    simp only [Key,mk_prod,mk_arrow,lift_id,mk_ord_toType,hpow]
    exact hmul le_rfl (hmul le_rfl (hmul hd (hmul hd hθ)))
  obtain ⟨e⟩ := hb
  let k (x : X) : Key := (w (r ∘ f x),paint ∘ f x,
    {p | f x p.1 ≤ f x p.2},{p | r (f x p.1) < r (f x p.2)},i x)
  refine ⟨e ∘ k,fun x y hxy => ?_⟩
  obtain ⟨hs,hrest⟩ := Prod.mk.inj (e.injective hxy)
  obtain ⟨hc,hrest⟩ := Prod.mk.inj hrest
  obtain ⟨ho,hrest⟩ := Prod.mk.inj hrest
  obtain ⟨hr,hp'⟩ := Prod.mk.inj hrest
  have hcomp := (hf x).compatible (hf y) (fun a b => Set.ext_iff.mp ho (a,b))
    (fun a b => Set.ext_iff.mp hr (a,b)) (hw _ _ hs)
    (fun j hrank => hpaint _ _ hrank (congrFun hc j)) (i x)
  rwa [hi' x,hp',hi' y] at hcomp

end InfinitaryCombinatorics.PCF
