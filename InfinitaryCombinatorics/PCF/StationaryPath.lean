import InfinitaryCombinatorics.PCF.NormalInitialPath

/-!
# Pull back the actual reflected set and continuous base
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
theorem ContinuousCut.reflected (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hs : ReflectsAt S i) :
    PcfProject.Stationary {t | w t ∈ S} := by
  letI := point_nonempty hr
  intro D hD
  obtain ⟨_,hx,t,ht,rfl⟩ := hs _
    (isClub_image_of_isNormal_of_isCofinal hw.into.1 hw.into.2 hD)
  exact ⟨t,hx,ht⟩

theorem ContinuousCut.pull_base (hw : ContinuousCut w i)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ContinuousBelow (fun t => k (w t)) := by
  intro t ht
  have hlim : w t ∈ StrictLimitPoints (univ : Set (Point δ)) := by
    obtain ⟨s,hs⟩ := not_isMin_iff.mp ht.not_isMin
    refine ⟨⟨w s,hw.normal.strictMono hs⟩,?_⟩
    intro z hz
    by_contra! he
    apply hz.not_ge
    apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
    rintro _ ⟨s,hs,rfl⟩
    exact le_of_not_gt fun h => (hw.normal.strictMono hs).not_ge (he _ (mem_univ _) h)
  intro ρ hρ
  obtain ⟨z,hz,hlt⟩ := hc _ (isSuccLimit_of_mem_strictLimitPoints_univ hlim) _ hρ
  by_contra! he
  apply hz.not_ge
  apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
  rintro _ ⟨s,hs,rfl⟩
  exact le_of_not_gt fun h => hlt.not_ge ((hg h).le.trans (he s hs))

end InfinitaryCombinatorics.PCF
