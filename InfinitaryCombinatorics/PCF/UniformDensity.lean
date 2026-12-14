import InfinitaryCombinatorics.PCF.RevisedDensity
import InfinitaryCombinatorics.PCF.TraceBases

/-!
# Uniform density below a cardinal of high cofinality

One exponent works on every smaller set, with the density bound
strictly below the target. This gives small rich stages for the
Boolean application of revised GCH in Abraham–Magidor, §8.3.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I X : Type u} {μ σ L : Cardinal.{u}}

/-- One exponent, but not necessarily a common bound on the sizes of the families. -/
def DensityBelow (L σ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, #X < L → ∃ P : Set (Set X), #P < L ∧ DenseSubsets P σ

theorem small_union_cof (hl : ℵ₀ ≤ L) (hi : #I < L.ord.cof)
    {F : I → Set X} (h : ∀ i, #(F i) < L) : #(⋃ i, F i) < L :=
  mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
    (mul_lt_of_lt hl (hi.trans_le (Ordinal.cof_ord_le _)) (iSup_lt_of_lt_cof_ord hi h)))

/-- A single cutoff works for all smaller spaces and all sufficiently
high cofinalities below μ. This is stronger than selecting one regular
exponent. It lets the application raise σ past a given chain condition. -/
theorem density_tail (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ < μ, σ ≤ κ.ord.cof → DensityBelow L κ := by
  classical
  have hm' := hl.trans_le (Ordinal.cof_ord_le L)
  have hl' := hu.le.trans hm'.le
  by_contra no
  have bad (i : Point μ) : ∃ X : Type u, #X < L ∧
      (ℵ₀ < #(Iio i) → ∃ κ < μ, #(Iio i) ≤ κ.ord.cof ∧
        ¬ ∃ P : Set (Set X), #P < L ∧ DenseSubsets P κ) := by
    by_cases h : ℵ₀ < #(Iio i)
    · have hn : ¬ ∀ κ < μ, #(Iio i) ≤ κ.ord.cof → DensityBelow L κ :=
        fun h' => no ⟨_,initial_small i,h,h'⟩
      unfold DensityBelow at hn
      push Not at hn
      obtain ⟨κ,hκ,hc,X,hx,hp⟩ := hn
      exact ⟨X,hx,fun _ => ⟨κ,hκ,hc,fun ⟨P,hP,he⟩ => hp P hP he⟩⟩
    exact ⟨Point μ,(mk_ord_toType _).trans_lt hm',fun hu => (h hu).elim⟩
  choose Y hy hb using bad
  let U := Point μ ⊕ (Σ i, Y i)
  have hu' : μ ≤ #U := (mk_ord_toType _).symm.trans_le (mk_le_of_injective Sum.inl_injective)
  have hsize : #U < L := by
    rw [mk_sum,lift_id,lift_id,mk_ord_toType,mk_sigma]
    exact add_lt_of_lt hl' hm' ((sum_le_mk_mul_iSup _).trans_lt
      (mul_lt_of_lt hl' ((mk_ord_toType _).trans_lt hm')
        (iSup_lt_of_lt_cof_ord ((mk_ord_toType _).trans_lt hl) hy)))
  obtain ⟨σ,hσ,hs,hd⟩ := revised_density hm hu hu'
  have ht : σ.ord < Ordinal.type (α := Point μ) (· < ·) := by
    rw [Ordinal.type_toType]
    exact ord_lt_ord.mpr hσ
  obtain ⟨i,hi⟩ := Ordinal.typein_surj _ ht
  have he : #(Iio i) = σ := (congrArg Ordinal.card hi).trans (card_ord σ)
  have hn := hb i
  rw [he] at hn
  obtain ⟨κ,hκ,hc,hbad⟩ := hn hs
  obtain ⟨P,hP,hp⟩ := hd κ hc hκ
  let e : Y i ↪ U := ⟨fun y => Sum.inr ⟨i,y⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
  obtain ⟨Q,hQ,hq⟩ := hp.transfer e
  exact hbad ⟨Q,hQ.trans_lt (hP.trans_lt hsize),hq⟩

theorem density_above (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof)
    {κ : Cardinal.{u}} (hk : κ < μ) :
    ∃ σ < μ, κ < σ ∧ ℵ₀ < σ ∧ σ.IsRegular ∧ DensityBelow L σ := by
  obtain ⟨δ,hδ,hd,h⟩ := density_tail hm hu hl
  have hlt := hm.isSuccLimit.succ_lt (max_lt hδ hk)
  have hr := isRegular_succ (hd.le.trans (le_max_left δ κ))
  have hl' := Order.lt_succ (max δ κ)
  refine ⟨_,hlt,(le_max_right _ _).trans_lt hl',hd.trans_le ?_,hr,h _ hlt ?_⟩
  · exact (le_max_left _ _).trans hl'.le
  · rw [hr.cof_ord]
    exact (le_max_left _ _).trans hl'.le

theorem density_below (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof) :
    ∃ σ < μ, ℵ₀ < σ ∧ σ.IsRegular ∧ DensityBelow L σ := by
  obtain ⟨σ,hσ,_,h⟩ := density_above hm hu hl hu
  exact ⟨σ,hσ,h⟩

/-- A transfinite succession of small enlargements. At limit stages
we first take all earlier values, and then apply the rule. -/
theorem small_stages [LinearOrder I] [WellFoundedLT I] (hl : ℵ₀ ≤ L)
    (hi : ∀ i : I, #(Iio i) < L.ord.cof) (F : I → Set X) (hf : ∀ i, #(F i) < L)
    (R : Set X → Set X → Prop)
    (h : ∀ A : Set X, #A < L → ∃ D : Set X, #D < L ∧ A ⊆ D ∧ R A D) :
    ∃ G : I → Set X, Monotone G ∧ (∀ i, #(G i) < L) ∧ (∀ i, F i ⊆ G i) ∧
      ∀ i, R (F i ∪ ⋃ j : Iio i, G j.val) (G i) := by
  let V := {D : Set X // #D < L}
  let A (i : I) (v : Iio i → V) := F i ∪ ⋃ j, (v j).val
  have step (i : I) (v : Iio i → V) :
      ∃ D : V, A i v ⊆ D.val ∧ R (A i v) D.val := by
    have ha : #(A i v) < L := (mk_union_le _ _).trans_lt
      (add_lt_of_lt hl (hf i) (small_union_cof hl (hi i) (fun j => (v j).property)))
    obtain ⟨D,hD,hd,hr⟩ := h _ ha
    exact ⟨⟨_,hD⟩,hd,hr⟩
  let G : I → V := wellFounded_lt.fix fun i v => (step i (fun j => v j.val j.property)).choose
  have hg (i : I) : A i (fun j => G j.val) ⊆ (G i).val ∧ R (A i (fun j => G j.val)) (G i).val := by
    have he : G i = (step i (fun j => G j.val)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step _ _).choose_spec
  refine ⟨fun i => (G i).val,?_,fun i => (G i).property,
    fun i => subset_union_left.trans (hg i).1,fun i => (hg i).2⟩
  intro i j hij x hx
  rcases hij.eq_or_lt with rfl|h
  · exact hx
  exact (hg j).1 (Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hx⟩))

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Closure under finite meets and complements, permitting the empty stage. -/
def BoolStage (D : Set B) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ⊓ y ∈ D ∧ xᶜ ∈ D

/-- Close one step under Boolean operations and the submeets
of all members of a dense family. -/
theorem DensityBelow.enlarge (h : DensityBelow L σ) (hl : ℵ₀ ≤ L) (ht : 2 ^ σ < L)
    {A : Set B} (ha : #A < L) :
    ∃ D : Set B, #D < L ∧ A ⊆ D ∧ (∀ x ∈ A, ∀ y ∈ A, x ⊓ y ∈ D ∧ xᶜ ∈ D) ∧
      ∀ S ⊆ A, #S = σ → ∃ P ⊆ S, #P = σ ∧ ∀ T ⊆ P, sInf T ∈ D := by
  obtain ⟨P,hP,hp⟩ := h A ha
  let U (p : P) := Subtype.val '' p.val
  let D := ⋃ p : P, sInf '' 𝒫 (U p)
  have hd : #D < L := by
    refine mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
      (mul_lt_of_lt hl hP ((ciSup_le' (f := fun p : P => #(sInf '' 𝒫 (U p))) ?_).trans_lt ht)))
    intro p
    refine mk_image_le.trans ((mk_powerset _).trans_le ?_)
    rw [show #(U p) = σ from (mk_image_eq Subtype.val_injective).trans (hp.1 _ p.property)]
  let W := range (fun p : A × A => p.1.val ⊓ p.2.val)
  have hw : #W < L := mk_range_le.trans_lt (by
    rw [mk_prod,lift_id]
    exact mul_lt_of_lt hl ha ha)
  refine ⟨A ∪ (W ∪ (Compl.compl '' A ∪ D)),(mk_union_le _ _).trans_lt
    (add_lt_of_lt hl ha ((mk_union_le _ _).trans_lt (add_lt_of_lt hl hw
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hl (mk_image_le.trans_lt ha) hd))))),
    subset_union_left,?_,?_⟩
  · intro x hx y hy
    exact ⟨Or.inr (Or.inl ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩),
      Or.inr (Or.inr (Or.inl (mem_image_of_mem _ hx)))⟩
  intro S hs hs'
  have he : Subtype.val '' ((Subtype.val : A → B) ⁻¹' S) = S :=
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hs)
  obtain ⟨p,hp',hp''⟩ := hp.2 ((Subtype.val : A → B) ⁻¹' S) (by
    rw [← mk_image_eq Subtype.val_injective, he,hs'])
  refine ⟨U ⟨p,hp'⟩,(image_mono hp'').trans he.subset,
    (mk_image_eq Subtype.val_injective).trans (hp.1 _ hp'),fun T hT => ?_⟩
  exact Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨p,hp'⟩,mem_image_of_mem _ hT⟩)))

theorem DensityBelow.rich (h : DensityBelow L σ) (hs : ℵ₀ ≤ σ)
    (hi : Order.succ σ < L.ord.cof) (ht : 2 ^ σ < L) {S : Set B} (hS : #S < L) :
    ∃ D : Set B, #D < L ∧ S ⊆ D ∧ BoolStage D ∧ MeetRich D σ := by
  let I := Point (Order.succ σ)
  let R (A D : Set B) := (∀ x ∈ A, ∀ y ∈ A, x ⊓ y ∈ D ∧ xᶜ ∈ D) ∧
    ∀ S ⊆ A, #S = σ → ∃ P ⊆ S, #P = σ ∧ ∀ T ⊆ P, sInf T ∈ D
  have hl := hs.trans ((cantor σ).trans ht).le
  obtain ⟨G,_,hg,hinc,hr⟩ := small_stages hl
    (fun i : I => (initial_small i).trans hi) (fun _ => S) (fun _ => hS) R
    (fun _ ha => h.enlarge hl ht ha)
  let D := ⋃ i, G i
  have bound (A : Set B) (ha : A ⊆ D) (hs' : #A ≤ σ) :
      ∃ i : I, A ⊆ S ∪ ⋃ j : Iio i, G j.val := by
    choose f hf using fun x : A => mem_iUnion.mp (ha x.property)
    have hn : ¬ IsCofinal (range f) := by
      intro he
      have hle := (Order.cof_le he).trans (mk_range_le.trans hs')
      rw [Ordinal.cof_toType,(isRegular_succ hs).cof_ord] at hle
      exact (Order.lt_succ σ).not_ge hle
    unfold IsCofinal at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,fun x hx => Or.inr (mem_iUnion.mpr
      ⟨⟨_,hi _ (mem_range_self ⟨x,hx⟩)⟩,hf ⟨x,hx⟩⟩)⟩
  obtain ⟨i⟩ := point_nonempty (isRegular_succ hs)
  refine ⟨D,small_union_cof hl ((mk_ord_toType _).trans_lt hi) hg,
    (hinc i).trans (subset_iUnion G i),?_,?_⟩
  · intro x hx y hy
    obtain ⟨j,hj⟩ := bound {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by
      exact (le_aleph0_iff_set_countable.mpr (by simp)).trans hs)
    obtain ⟨ha,hb⟩ := (hr j).1 _ (hj (by simp : x ∈ ({x,y} : Set B)))
      _ (hj (by simp : y ∈ ({x,y} : Set B)))
    exact ⟨mem_iUnion.mpr ⟨_,ha⟩,mem_iUnion.mpr ⟨_,hb⟩⟩
  · intro A ha hA
    obtain ⟨j,hj⟩ := bound A ha hA.le
    obtain ⟨P,hp,hP,he⟩ := (hr j).2 A hj hA
    exact ⟨P,hp,hP,fun T hT => mem_iUnion.mpr ⟨_,he T hT⟩⟩

theorem rich_stages_above (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof)
    {κ : Cardinal.{u}} (hk : κ < μ) :
    ∃ σ < μ, κ < σ ∧ ℵ₀ < σ ∧ σ.IsRegular ∧
      ∀ S : Set B, #S < L → ∃ D : Set B, #D < L ∧ S ⊆ D ∧ BoolStage D ∧ MeetRich D σ := by
  obtain ⟨σ,hσ,hk',hs,hr,h⟩ := density_above hm hu hl hk
  exact ⟨σ,hσ,hk',hs,hr,fun _ hS => h.rich hs.le ((hm.isSuccLimit.succ_lt hσ).trans hl)
    ((hm.isStrongPrelimit hσ).trans (hl.trans_le (Ordinal.cof_ord_le _))) hS⟩

theorem rich_stages (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ < L.ord.cof) :
    ∃ σ < μ, ℵ₀ < σ ∧ σ.IsRegular ∧
      ∀ S : Set B, #S < L → ∃ D : Set B, #D < L ∧ S ⊆ D ∧ BoolStage D ∧ MeetRich D σ := by
  obtain ⟨σ,hσ,_,h⟩ := rich_stages_above (B := B) hm hu hl hu
  exact ⟨σ,hσ,h⟩

end InfinitaryCombinatorics.PCF
