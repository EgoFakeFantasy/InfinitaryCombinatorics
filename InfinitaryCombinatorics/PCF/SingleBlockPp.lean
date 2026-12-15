import InfinitaryCombinatorics.PCF.RowCapture
import InfinitaryCombinatorics.PCF.StrictCoverSpectrum

/-!
# One-block covering from a minimal pseudopower

Shelah, Further cardinal arithmetic (Sh:430), Claim 1.1, pp. 63–65.
We use stationary approachability at θ⁺ in place of a sequence of
elementary submodels. This lets the size θ of the test sets vary from
cf μ to any cardinal below μ. One last union gives a family valid for
all these sizes. Uncountable cofinality is used in the common cutoff;
there is no constraint on smaller singular pseudopowers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ θ σ : Cardinal.{u}}

/-- A single containing block for each set of size at most θ, where
θ need not be regular. Fix the ladders before seeing any test set. -/
theorem single_blocks_of_minimal_pp (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hμ : pseudopower μ = Order.succ μ) (hθ : μ.ord.cof ≤ θ) (ht : θ < μ) :
    ∃ P : Set (Set (Point μ)), #P ≤ Order.succ μ ∧ (∀ B ∈ P, #B < μ) ∧
      ∀ S : Set (Point μ), #S ≤ θ → ∃ B ∈ P, S ⊆ B := by
  classical
  have hin := hu.le.trans hθ
  have hs := hm.isSuccLimit.succ_lt ht
  obtain ⟨A,ha,hstat⟩ := stationary_approachable_succ_singular hm (isRegular_succ hin) hs
  let T := {δ | Order.cof (Iio δ) = Order.succ θ ∧ Approachable A δ}
  have hδ (δ : T) : Order.cof (Iio δ.val) = Order.succ θ := δ.property.1
  have hD (δ : T) : Approachable A δ.val := δ.property.2
  unfold Approachable at hD
  choose D hd hlim htype hcode using hD
  have hsize (δ : T) : #(D δ) < μ := by
    have he : #(D δ) = Order.succ θ := by
      simpa only [Ordinal.card_type,card_ord,hδ δ] using congrArg Ordinal.card (htype δ)
    exact he.trans_lt hs
  obtain ⟨c,hc,hf,_,_,_⟩ := singular_scale hm
  let b (j) := max (Order.succ θ) (c j)
  have hb : Monotone b := fun _ _ h => max_le_max le_rfl (hc.monotone h)
  have hg : Factors b μ := by
    refine ⟨fun i => ?_,fun i => max_lt hs (hf.below i),fun ξ hξ => ?_⟩
    · unfold b
      rcases le_total (Order.succ θ) (c i) with h|h
      · rw [max_eq_right h]
        exact hf.regular i
      rw [max_eq_left h]
      exact isRegular_succ hin
    obtain ⟨j,hj⟩ := hf.tend ξ hξ
    exact ⟨j,fun i hi => (hj i hi).trans_le (le_max_right _ _)⟩
  obtain ⟨C,hC,hcard⟩ := Order.exists_cof_eq (Point μ)
  have hcc : #C ≤ θ := (hcard.trans (Ordinal.cof_toType _)).trans_le hθ
  obtain ⟨h,hh⟩ := cofinalTable_exists μ
  obtain ⟨F,hF⟩ := prefix_comparison_rows hm hμ hin ht hg
    (fun t => Order.lt_succ_iff.mp (ha t)) hcc h
  let B (q : T × Point μ.ord.cof) := rowHull h F (D q.1) (rowSeed C (rowCut b q.2))
  have hw : #(T × Point μ.ord.cof) ≤ Order.succ μ := by
    simp only [mk_prod,lift_id]
    exact mul_le_of_le (hm.aleph0_le.trans (Order.le_succ _))
      ((mk_set_le T).trans_eq (mk_ord_toType _))
      ((mk_ord_toType _).trans_le (hm.cof_ord_lt.le.trans (Order.le_succ _)))
  refine ⟨range B,mk_range_le.trans hw,forall_mem_range.mpr (fun q =>
    rowHull_small (hu.trans hm.cof_ord_lt) (hsize q.1)
      (rowSeed_small hm (hcc.trans_lt ht) (rowCut_lt hg q.2))),fun S hS => ?_⟩
  obtain ⟨E,hE,hcmp⟩ := hF S hS
  obtain ⟨δ,ht',he⟩ := hstat E hE
  let p : T := ⟨δ,ht'⟩
  have hp := hcmp δ he (D p) (hlim p) (hcode p)
  obtain ⟨i,hi⟩ := hp.subset hm hu hb hg
    (fun _ => (Order.lt_succ _).trans_le (le_max_left _ _))
    hh hC (hd p) (hlim p) ((hθ.trans_lt (Order.lt_succ _)).trans_eq (hδ p).symm)
  exact ⟨B (p,i),mem_range_self _,fun _ hx => hi (subset_rowHull _ _ _ _ (Or.inr hx))⟩

/-- The same family handles *all* sets of size less than μ. The
containing blocks also have size strictly less than μ. -/
theorem all_single_blocks_of_minimal_pp (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hμ : pseudopower μ = Order.succ μ) :
    ∃ P : Set (Set (Point μ)), #P ≤ Order.succ μ ∧ (∀ B ∈ P, #B < μ) ∧
      ∀ S : Set (Point μ), #S < μ → ∃ B ∈ P, S ⊆ B := by
  obtain ⟨a,_,ha,hb,_,_⟩ := singular_scale hm
  choose P hp hb' hc using fun i => single_blocks_of_minimal_pp hm hu hμ
    (hb i).le (ha.below i)
  refine ⟨⋃ i, P i,union_size (hm.aleph0_le.trans (Order.le_succ _))
    ((mk_ord_toType _).trans_le (hm.cof_ord_lt.le.trans (Order.le_succ _))) hp,?_,?_⟩
  · intro B hB
    obtain ⟨i,hi⟩ := mem_iUnion.mp hB
    exact hb' i B hi
  intro S hS
  obtain ⟨i,hi⟩ := ha.tend _ hS
  obtain ⟨B,hB,h⟩ := hc i S (hi i le_rfl).le
  exact ⟨B,mem_iUnion.mpr ⟨i,hB⟩,h⟩

/-- In the full nontrivial window both the strict covering number
and the strict Γ pseudopower take their least possible value. -/
theorem strictCov_of_minimal_pp (hX : #X = μ)
    (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) (hμ : pseudopower μ = Order.succ μ)
    (hl : μ.ord.cof < θ) (ht : θ ≤ μ) (hσ : 1 < σ) (hs : σ ≤ μ.ord.cof) :
    strictCov X μ θ σ = Order.succ μ := by
  refine le_antisymm ((strictCov_spec ht hσ).2 ?_)
    ((GammaRepresentable.succ hm hs hl).le_pp.trans (pp_le_strictCov hX ht hσ))
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (mk_ord_toType _).symm)
  apply StrictCoverBound.of_embedding _ e.toEmbedding
  obtain ⟨P,hp,hb,hc⟩ := all_single_blocks_of_minimal_pp hm hu hμ
  refine ⟨P,hp,hb,fun S hS => ?_⟩
  obtain ⟨B,hB,h⟩ := hc S (hS.trans_le ht)
  exact ⟨{B},singleton_subset_iff.mpr hB,by simpa using hσ,by simpa using h⟩

/-- Shelah, Sh:430, Claim 1.1, plus the converse supplied by the
general covering lower bound. No strong limit assumption. -/
theorem minimal_pp_iff_single_cover (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) :
    pseudopower μ = Order.succ μ ↔
      strictCov (Point μ) μ (Order.succ μ.ord.cof) 2 = Order.succ μ := by
  have ht := Order.succ_le_iff.mpr hm.cof_ord_lt
  have hσ : (2 : Cardinal.{u}) ≤ ℵ₀ := by simp
  refine ⟨fun hμ => strictCov_of_minimal_pp (mk_ord_toType _) hm hu hμ
    (Order.lt_succ _) ht one_lt_two (hσ.trans hu.le),fun h => ?_⟩
  refine le_antisymm ?_ (ppAt_bounds hm le_rfl).1
  rw [← ppGammaStrict_cof hm]
  exact (ppGammaStrict_mono μ le_rfl hσ).trans
    ((pp_le_strictCov (mk_ord_toType μ) ht one_lt_two).trans_eq h)

end InfinitaryCombinatorics.PCF
