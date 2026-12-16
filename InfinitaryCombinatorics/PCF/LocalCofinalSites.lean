import InfinitaryCombinatorics.PCF.InitialClubRestriction

/-!
# Inside the given cut, find stations of countable cofinality
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
theorem ContinuousCut.preserves_initial_cof (hw : ContinuousCut w i)
    {t : Point κ} (ht : Order.IsSuccLimit t) :
    Order.cof (Iio (w t)) = Order.cof (Iio t) := by
  let r : Iio t → Iio (w t) := fun s => ⟨w s.val,hw.normal.strictMono s.property⟩
  have hm : StrictMono r := fun _ _ h => hw.normal.strictMono h
  have hc : IsCofinal (range r) := by
    intro z
    by_contra! hn
    apply (show z.val < w t from z.property).not_ge
    apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
    rintro _ ⟨s,hs,rfl⟩
    exact (show r ⟨s,hs⟩ < z from hn _ (mem_range_self _)).le
  exact (Order.cof_congr_of_strictMono hm hc).symm

/-- This is about the cofinality of each original station, not the
cofinality of its intersection with a chosen set. -/
theorem countable_stations_reflect (hi : ℵ₀ < Order.cof (Iio i)) :
    ReflectsAt {j | Order.cof (Iio j) = ℵ₀} i := by
  intro D hD
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := Order.cof (Iio i)) (i := i) rfl hi
  letI := point_nonempty hr
  have hp := isClub_preimage_of_isNormal_of_isCofinal hw.into.1 hw.into.2 hi.ne' hD
  obtain ⟨t,ht,hx⟩ := club_cof_point isRegular_aleph0 hr hi hp
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  exact ⟨⟨w t,hw.lt t⟩,(hw.preserves_initial_cof hl).trans ht,
    strictLimitPoints_subset_of_dirSupClosed hp.dirSupClosed hx⟩

end InfinitaryCombinatorics.PCF
