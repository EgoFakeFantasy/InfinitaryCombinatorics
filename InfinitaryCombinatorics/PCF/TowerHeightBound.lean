import InfinitaryCombinatorics.PCF.TowerTraceProduct

/-!
# Compare a normal witness to the original bounded-ideal recursion
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
theorem RecurrentPrefixTower.reflected_bound (h : RecurrentPrefixTower k μ G E Q T V b)
    (hF : NormalHeight F) (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hs : S ⊆ T) (href : ReflectsAt S i)
    (hcap : ∀ j ∈ S, b j ≤ F (k j)) : b i ≤ F (k i) := by
  obtain ⟨U,hU,ν,hbν,hval⟩ := h.reflected_law hF hu hp hg hc hi hs href hcap
  have hlim := initial_acc (one_lt_aleph0.trans hi) (stationary_isCofinal href)
  have hle : (cutWindow (S ∩ Iio i) i hlim.1).Le U := by
    rintro P ⟨t,ht,hP⟩
    exact U.subset_small (U.eventually_and hU.sites (hU.finalSeg t ht)) fun j hj h' =>
      hP j h'.1 h'.2 hj
  have hk (j) : δ < k j := (mk_ord_toType _).symm.trans_lt (hp j)
  have hb := h.table.progressive (fun j => (hu.trans (hk j)).le) hp
  obtain ⟨s⟩ := strict_scale_of_tcf (fun j => (hb j).1) (h.restrict hs hlim) (hb i).1
  have ht := tcf_of_scale b (hb i).1 ((s.withLargerIdeal _ hle).toScale hU.ultra.1)
  exact (unique_tcf _ ht hval).trans_le hbν

/-- If the envelope fails at a cut of uncountable cofinality, it
fails on the whole tower trace of a club below that very cut. -/
theorem RecurrentPrefixTower.reflects_above (h : RecurrentPrefixTower k μ G E Q T V b)
    (hF : NormalHeight F) (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hover : F (k i) < b i) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T → F (k j.val) < b j.val := by
  have no : ¬ ReflectsAt {j ∈ T | b j ≤ F (k j)} i := fun hr =>
    hover.not_ge (h.reflected_bound hF hu hp hg hc hi (fun _ h' => h'.1) hr (fun _ h' => h'.2))
  obtain ⟨D,hD,hnot⟩ := (not_stationary_iff_exists_club_avoids _).mp no
  exact ⟨D,hD,fun j hj ht => lt_of_not_ge fun hl => hnot j hj ⟨ht,hl⟩⟩

end InfinitaryCombinatorics.PCF
