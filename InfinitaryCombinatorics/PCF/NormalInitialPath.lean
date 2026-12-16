import InfinitaryCombinatorics.PCF.StationaryHeight

/-!
# A continuous parametrization at a prescribed limit point
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- Produce a continuous path to this exact point, not just some
point of the same cofinality. Smooth a fundamental sequence by taking
the least strict upper bound of each proper initial segment. -/
theorem normal_path_to_cut (he : κ = Order.cof (Iio i)) (hu : ℵ₀ < κ) :
    κ.IsRegular ∧ ∃ w : Point κ → Point δ, ContinuousCut w i := by
  classical
  have hκ : κ.IsRegular := by
    rw [he,← Ordinal.cof_type]
    apply isRegular_cof
    rw [← Ordinal.one_lt_cof_iff,Ordinal.cof_type,← he]
    exact one_lt_aleph0.trans hu
  letI := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨q,hq,hco⟩ := fundamental he
  let A (t : Point κ) := {z | ∀ s < t, (q s).val < z}
  have hmin (t) : ∃ z ∈ A t, ∀ y ∈ A t, z ≤ y := by
    obtain ⟨z,hz,hl⟩ := wellFounded_lt.has_min (A t)
      ⟨(q t).val,fun _ hs => hq hs⟩
    exact ⟨z,hz,fun y hy => le_of_not_gt (hl y hy)⟩
  choose w hw hm using hmin
  have hb (t) : w t ≤ (q t).val := hm t _ (fun _ hs => hq hs)
  refine ⟨hκ,w,⟨?_,?_⟩,fun t => (hb t).trans_lt (q t).property,?_⟩
  · exact fun s t h => (hb s).trans_lt (hw t s h)
  · intro t ht z hz
    apply hm
    intro r hr
    obtain ⟨s,hs,hrs⟩ := ht.lt_iff_exists_lt.mp hr
    exact (hw s r hrs).trans_le (hz (mem_image_of_mem _ hs))
  intro z hz
  obtain ⟨_,⟨s,rfl⟩,hle⟩ := hco ⟨z,hz⟩
  obtain ⟨t,ht⟩ := exists_gt s
  exact ⟨t,(show z ≤ (q s).val from hle).trans_lt (hw t s ht)⟩

end InfinitaryCombinatorics.PCF
