import InfinitaryCombinatorics.PCF.FeedbackScale
import InfinitaryCombinatorics.PCF.RowComparison

/-!
# Uniform comparison at approachable limits

The movable second hull in Shelah, Sh:430, Claim 1.1, is built from
the very same rows as the first one. We construct these rows before
seeing a test set S. For that S, a club then works for every ladder
coded by the given list at points of the club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ θ : Cardinal.{u}} {a : Point μ → Cardinal.{u}}

/-- Index regular factors by their anchors. The filler factor at
unused coordinates has size θ⁺, so every prefix still has a
strict bound in the full product. -/
theorem anchor_factors (hm : μ.IsSingular) (hθ : ℵ₀ ≤ θ) (ht : θ < μ) :
    ∃ a : Point μ → Cardinal.{u}, (∀ i, (a i).IsRegular) ∧
      (∀ i, θ < a i) ∧ (∀ i, a i < μ) ∧
      ∀ w, cofAnchor w = w → Order.succ θ < #(Iio w) → a w = #(Iio w) := by
  classical
  have he (w : Point μ) : ∃ ρ : Cardinal.{u}, ρ.IsRegular ∧
      θ < ρ ∧ ρ < μ ∧
      (cofAnchor w = w → Order.succ θ < #(Iio w) → ρ = #(Iio w)) := by
    by_cases h : cofAnchor w = w ∧ Order.succ θ < #(Iio w)
    · have hl := (Order.lt_succ _).trans h.2
      exact ⟨_,cofAnchor_regular h.1 (hθ.trans hl.le),hl,initial_small _,fun _ _ => rfl⟩
    exact ⟨_,isRegular_succ hθ,Order.lt_succ _,hm.isSuccLimit.succ_lt ht,
      fun hy hlt => (h ⟨hy,hlt⟩).elim⟩
  choose b hb hl hu hv using he
  exact ⟨b,hb,hl,hu,hv⟩

/-- A single section bounds the traces on all the regular factors
simultaneously, also at coordinates not belonging to the hull. -/
theorem section_above_traces (hr : ∀ i, (a i).IsRegular)
    (hl : ∀ i, θ < a i)
    (e : ∀ i, Point (a i) ↪o Point μ)
    {M : Set (Point μ)} (hs : #M ≤ θ) :
    ∃ g : Section a, ∀ w, ∀ z, e w z ∈ M → z < g w := by
  let Q w := e w ⁻¹' M
  have hQ (w) : #(Q w) < a w :=
    (mk_preimage_of_injective _ _ (e w).injective).trans_lt (hs.trans_lt (hl w))
  choose g hg using fun w => strict_bound (hr w) (hQ w) (fun z : Q w => z.val)
  exact ⟨g,fun w z hz => hg w ⟨z,hz⟩⟩

variable {c : Point μ.ord.cof → Cardinal.{u}}

/-- All sufficiently closed approachable limits satisfy the prefix
test for S. The rows F are fixed before S and before choosing any
particular ladder, and their support sets are actual row hulls. -/
theorem prefix_comparison_rows (hm : μ.IsSingular)
    (hμ : pseudopower μ = Order.succ μ) (hθ : ℵ₀ ≤ θ) (ht : θ < μ) (hc : Factors c μ)
    {A : Point (Order.succ μ) → Set (Point (Order.succ μ))}
    (ha : ∀ t, #(A t) ≤ θ)
    {C : Set (Point μ)} (hC : #C ≤ θ)
    (h : Point μ → Point μ → Point μ) :
    ∃ F : Point (Order.succ μ) → Point μ → Point μ,
      ∀ S : Set (Point μ), #S ≤ θ →
        ∃ E : Set (Point (Order.succ μ)), IsClub E ∧ ∀ δ ∈ E, ∀ D,
          δ ∈ StrictLimitPoints D →
          (∀ y < δ, ∃ t < δ, A t = D ∩ Iio y) →
          PrefixComparison h F D δ S C θ c := by
  classical
  have hk := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  letI := point_nonempty hk
  obtain ⟨a,hr,hl,hu,hw⟩ := anchor_factors hm hθ ht
  choose e he using fun i => initial_chart (hu i).le
  have hj := (mk_ord_toType _).trans_lt hm.cof_ord_lt
  obtain ⟨f,_,hf⟩ := rowHull_scale hm hμ hr hu hj.le
    (fun t => (ha t).trans_lt ht)
    (fun j => rowSeed_small hm (hC.trans_lt ht) (hc.below j))
    h (fun i => e i)
  let F (x : Point (Order.succ μ)) (i : Point μ) := e i (f x i)
  refine ⟨F,fun S hs => ?_⟩
  have hsize : #(C ∪ S : Set (Point μ)) ≤ θ :=
    (mk_union_le _ _).trans ((add_le_add hC hs).trans_eq (add_eq_self hθ))
  let M (t) := rowHull h F (A t) (C ∪ S)
  have hm' (t) : #(M t) ≤ θ := rowHull_size hθ (ha t) hsize
  choose g hg using fun t => section_above_traces hr hl e (hm' t)
  choose r hr' using fun t j => hf t j (g t)
  choose u hu' using fun t => strict_bound (isRegular_succ hm.aleph0_le)
    (hj.trans (Order.lt_succ μ)) (r t)
  obtain ⟨E,hE,hclosed⟩ := club_closed_below (isRegular_succ hm.aleph0_le)
    (hm.aleph0_le.trans_lt (Order.lt_succ _)) u
  refine ⟨E,hE,fun δ hδ D hd hcode y j => ?_⟩
  obtain ⟨t,ht,heq⟩ := hcode y.val y.property
  obtain ⟨q,hq,hlt,_⟩ := hd.2 (u t) (hclosed _ hδ _ ht)
  obtain ⟨ξ,hξ,hb⟩ := hr' t j q ((hu' t j).trans hlt)
  refine ⟨ξ,hξ,?_⟩
  rw [← heq]
  intro w hboth hfix hbig hlow x hx hxw
  have hsub : A t ⊆ D := by rw [heq]; exact inter_subset_left
  have hw' := hw w hfix hbig
  have he' : a w = Order.cof (Iio w) := hw'.trans (by rw [← cofAnchor_card,hfix])
  have hx' := ((cofAnchor_lt_iff w x).mp (hxw.trans_eq hfix.symm)).trans_eq he'.symm
  obtain ⟨z,hz⟩ := (he w x).mpr hx'
  have hz' : e w z ∈ M t := hz.symm ▸ hx
  have hg' := (hg t w z hz').trans (hb w hboth.2 (hlow.trans_eq hw'.symm))
  exact ⟨F q w,⟨rowHull_row hq (rowHull_mono hsub Subset.rfl hboth.1),
    rowHull_row hq (rowHull_mono hsub Subset.rfl hboth.2)⟩,
    (hz.symm.trans_lt ((e w).strictMono hg')).le,
    ((cofAnchor_lt_iff w _).mpr (((he w _).mp
      (mem_range_self _)).trans_eq he')).trans_eq hfix⟩

end InfinitaryCombinatorics.PCF
