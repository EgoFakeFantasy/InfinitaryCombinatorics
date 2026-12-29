import InfinitaryCombinatorics.PCF.CountablePcfGenerators

/-!
# Cofinal families of countable rows

First cover the countable subsets of an ℵ₁-sized set by initial segments
of a fixed enumeration. On each segment the truncated PCF ideal has a
countable cofinal family. Intersections combine downward-closed row tests.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal

universe u
variable {X : Type u} {a : X → Cardinal.{u}} {u₀ : Cardinal.{u}}

/-- A family has an inclusion-cofinal subfamily of size at most ℵ₁. -/
def RowCofinal (F : Set (Set X)) : Prop :=
  ∃ B ⊆ F, #B ≤ ℵ₁ ∧ ∀ v ∈ F, ∃ w ∈ B, v ⊆ w

/-- Countable rows on which every supported cofinality is at most the cut. -/
def GoodRows (a : X → Cardinal.{u}) (u₀ : Cardinal.{u}) : Set (Set X) :=
  {v : Set X | v.Countable ∧ ∀ τ, OnSupport a v τ → τ ≤ u₀}

theorem small_countable_rows {s : Set X} (size : #s ≤ ℵ₁) :
    RowCofinal {v : Set X | v.Countable ∧ v ⊆ s} := by
  obtain ⟨e⟩ : Nonempty (s ↪ Point (ℵ₁ : Cardinal.{u})) :=
    size.trans_eq (mk_ord_toType _).symm
  let B (i : Point (ℵ₁ : Cardinal.{u})) := Subtype.val '' (e ⁻¹' Iio i)
  refine ⟨range B,?_,mk_range_le.trans_eq (mk_ord_toType _),?_⟩
  · rintro _ ⟨i,rfl⟩
    have hc := le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (initial_small i))
    exact ⟨(hc.preimage e.injective).image _,Subtype.coe_image_subset s _⟩
  rintro v ⟨hc,sub⟩
  obtain ⟨i,hi⟩ := strict_bound isRegular_aleph_one (hc.le_aleph0.trans_lt aleph0_lt_aleph_one)
    (fun x : v => e ⟨x.val,sub x.property⟩)
  exact ⟨B i,mem_range_self i,fun x hx => ⟨⟨x,sub hx⟩,hi ⟨x,hx⟩,rfl⟩⟩

/-- Use the restricted product on one countable set, then return the
generators to the original index type. -/
private theorem good_rows_on (h : QuietThrough u₀)
    (hr : ∀ i, (a i).IsRegular) (large : ∀ i, ℵ₁ < a i) {s : Set X} (hc : s.Countable) :
    ∃ C : Set (Set X), C.Countable ∧ C ⊆ GoodRows a u₀ ∧
      ∀ v ∈ GoodRows a u₀, v ⊆ s → ∃ w ∈ C, v ⊆ w := by
  let p : s → X := Subtype.val
  have hp (i : s) : #s < a (p i) := hc.le_aleph0.trans_lt (aleph0_lt_aleph_one.trans (large _))
  have transfer (T : Set s) :
      p '' T ∈ GoodRows a u₀ ↔ (belowIdeal (a ∘ p) (Order.succ u₀)).Small (· ∈ T) := by
    rw [← below_image_iff p hr hp T,below_iff_onSupport hr]
    exact ⟨fun hv τ hτ => Order.lt_succ_iff.mpr (hv.2 τ hτ),
      fun hs => ⟨hc.mono (Subtype.coe_image_subset s T),
        fun τ hτ => Order.lt_succ_iff.mp (hs τ hτ)⟩⟩
  obtain ⟨C,count,small,cover⟩ := h.countable_generators (a := a ∘ p) hc.le_aleph0
    (fun i => hr (p i)) (fun i => large (p i))
  refine ⟨_,count.image (fun T => p '' T),?_,?_⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact (transfer T).mpr (small T hT)
  intro v hv sub
  have eq : p '' (p ⁻¹' v) = v := Subtype.coe_image_of_subset sub
  obtain ⟨T,hT,inc⟩ := cover _ ((transfer (p ⁻¹' v)).mp (by rw [eq]; exact hv))
  exact ⟨p '' T,mem_image_of_mem _ hT,eq.ge.trans (image_mono inc)⟩

/-- Countable generation on each countable segment gives at most ℵ₁
many good rows cofinal among all good rows. -/
theorem QuietThrough.good_rows (h : QuietThrough u₀) (size : #X ≤ ℵ₁)
    (hr : ∀ i, (a i).IsRegular) (large : ∀ i, ℵ₁ < a i) :
    RowCofinal (GoodRows a u₀) := by
  obtain ⟨B,good,sz,cover⟩ := small_countable_rows (s := (univ : Set X))
    (by rw [mk_univ]; exact size)
  choose C count sub cof using fun s : B => good_rows_on h hr large (good s.property).1
  refine ⟨⋃ s, C s,iUnion_subset sub,union_size aleph0_lt_aleph_one.le sz
    (fun s => (count s).le_aleph0.trans aleph0_lt_aleph_one.le),?_⟩
  intro v hv
  obtain ⟨s,hs,inc⟩ := cover v ⟨hv.1,subset_univ _⟩
  obtain ⟨w,hw,inc'⟩ := cof ⟨s,hs⟩ v hv inc
  exact ⟨w,mem_iUnion.mpr ⟨⟨s,hs⟩,hw⟩,inc'⟩

/-- Intersect pairs of cofinal rows to enforce both tests at once. -/
theorem RowCofinal.inter {F G : Set (Set X)} (hf : RowCofinal F) (hg : RowCofinal G)
    (df : ∀ v ∈ F, ∀ w ⊆ v, w ∈ F) (dg : ∀ v ∈ G, ∀ w ⊆ v, w ∈ G) :
    RowCofinal (F ∩ G) := by
  obtain ⟨B,hB,sB,cB⟩ := hf
  obtain ⟨C,hC,sC,cC⟩ := hg
  let d (p : B × C) := p.1.val ∩ p.2.val
  refine ⟨range d,?_,mk_range_le.trans ?_,?_⟩
  · rintro _ ⟨⟨b,c⟩,rfl⟩
    exact ⟨df _ (hB b.property) _ inter_subset_left,dg _ (hC c.property) _ inter_subset_right⟩
  · simp only [mk_prod,lift_id]
    exact (mul_le_mul' sB sC).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
  rintro v ⟨hv,hw⟩
  obtain ⟨b,hb,ib⟩ := cB v hv
  obtain ⟨c,hc,ic⟩ := cC v hw
  exact ⟨_,mem_range_self (f := d) (⟨b,hb⟩,⟨c,hc⟩),subset_inter ib ic⟩

end InfinitaryCombinatorics.PCF
