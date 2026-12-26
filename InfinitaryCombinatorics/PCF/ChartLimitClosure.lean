import InfinitaryCombinatorics.PCF.CoherentApproach

/-! # Closed cuts of the successor charts

At a fixed z the bound on limit points is calculated before choosing
the chart index. This gives closure under limits of all subsets of size
below the cofinality of the index, including subsets chosen afterwards.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {χ σ : Cardinal.{u}}

theorem small_limit_points_below (hk : ℵ₀ ≤ χ) {A : Set X} (ha : #A < χ) (z : X) :
    #(StrictLimitPoints A ∩ Iio z : Set X) < χ := by
  have h := limit_cut_le (mem_insert z A)
  have hs : #(insert z A : Set X) < χ :=
    mk_insert_le.trans_lt (add_lt_of_lt hk ha (one_lt_aleph0.trans_le hk))
  exact (mk_le_mk_of_subset
    (inter_subset_inter_left _ (strictLimitPoints_mono (subset_insert z A)))).trans_lt
      (h.trans_lt ((mk_le_mk_of_subset inter_subset_left).trans_lt hs))

/-- An entire club of indices is closed under the short limits, for
the designated row. There is no assertion that one club works for all z. -/
theorem chartSegment_limit_club (hr : χ.IsRegular) (hu : ℵ₀ < χ)
    {e : X → X → Point χ} (he : ∀ z, InjOn (e z) (Iio z)) (z : X) :
    ∃ C : Set (Point χ), IsClub C ∧ ∀ i ∈ C, ∀ A ⊆ chartSegment e z i,
      #A < Order.cof (Iio i) → StrictLimitPoints A ∩ Iio z ⊆ chartSegment e z i := by
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hr hu
  choose k hk using fun t => strict_bound hr
    (small_limit_points_below hr.aleph0_le (chartSegment_small he z t) z)
    (fun x => e z x.val)
  have hd := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hr) (fun t => Ici (k t))
    (fun _ => PcfProject.isClub_Ici _)
  refine ⟨_,hd,fun i hi A hA ha x hx => ⟨hx.2,?_⟩⟩
  let f : A → Iio i := fun a => ⟨e z a.val,(hA a.property).2⟩
  have hnc : ¬ IsCofinal (range f) :=
    fun hc => ha.not_ge ((Order.cof_le hc).trans mk_range_le)
  obtain ⟨t,ht⟩ := not_forall.mp hnc
  have small : A ⊆ chartSegment e z t.val := by
    intro a h
    exact ⟨(hA h).1,lt_of_not_ge fun bad =>
      ht ⟨_,mem_range_self (f := f) (⟨a,h⟩ : A),bad⟩⟩
  exact (hk t.val ⟨x,strictLimitPoints_mono small hx.1,hx.2⟩).trans_le (hi _ t.property)

/-- Keep the prescribed short set and coherence at every member while
choosing the cofinality of the chart index. -/
theorem chartSegment_with_limits (hr : χ.IsRegular) (hr' : σ.IsRegular) (hlt : σ < χ)
    {e : X → X → Point χ} (he : ∀ z, InjOn (e z) (Iio z))
    {z : X} {U : Set X} (hs : U ⊆ Iio z) (hu : #U < χ) :
    ∃ i, Order.cof (Iio i) = σ ∧ U ⊆ chartSegment e z i ∧
      (∀ y ∈ chartSegment e z i, chartSegment e y i = chartSegment e z i ∩ Iio y) ∧
      ∀ A ⊆ chartSegment e z i, #A < σ →
        StrictLimitPoints A ∩ Iio z ⊆ chartSegment e z i := by
  have hχ := hr'.aleph0_le.trans_lt hlt
  obtain ⟨C,hC,coh⟩ := chartSegment_club hr hχ he hs hu
  obtain ⟨D,hD,lim⟩ := chartSegment_limit_club hr hχ he z
  have hcd := hC.inter (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hr hχ) hD
  obtain ⟨i,hi,hp⟩ := club_cof_point hr' hr hlt hcd
  obtain ⟨ic,id⟩ := strictLimitPoints_subset_of_dirSupClosed hcd.dirSupClosed hp
  exact ⟨i,hi,(coh i ic).1,(coh i ic).2,fun A ha h => lim i id A ha (h.trans_eq hi.symm)⟩

end InfinitaryCombinatorics.PCF
