import InfinitaryCombinatorics.MAD.SupportRefinement
import InfinitaryCombinatorics.MAD.ModuloPMap

/-!
# Analytic sources of Katětov reductions

When the base ideal is Fσ, all small inverse images together either use
countably many generators or at least 𝔞_T generators. The same map
therefore works after countable thinning below 𝔞_T. No P-ideal hypothesis
is imposed on the source.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal MeasureTheory

variable {J K : SetIdeal ℕ} {A : Set (Set ℕ)} {g : ℕ → ℕ}

theorem ADMod.compactPartitionNumber_le_pullbackSupport (ha : ADMod J A)
    (hf : FSigma J) (hk : AnalyticSet K.codes) (hg : KatetovMap K (generatedMod J A) g)
    (many : ¬ (pullbackSupport J A K g).Countable) :
    compactPartitionNumber ≤ #(pullbackSupport J A K g) := by
  classical
  obtain ⟨P,_,_,d,hd,eq⟩ := analyticSet_iff_exists_polishSpace_range.mp hk
  let c (p : P) (n : ℕ) := d p (g n)
  have hc : Continuous c := continuous_pi fun n => (continuous_apply (g n)).comp hd
  have small (p : P) : K.Small (fun n => d p n = true) :=
    show d p ∈ K.codes by rw [← eq]; exact mem_range_self _
  have spec : pullbackSupport J A K g = ⋃ p, supportMod J A {n | c p n = true} := by
    ext a
    rw [mem_pullbackSupport_iff,mem_iUnion]
    constructor
    · rintro ⟨s,hs,hit⟩
      let b (n : ℕ) := decide (n ∈ s)
      have code : {n | b n = true} = s := by ext n; simp [b]
      have mem : b ∈ K.codes := by
        change K.Small (· ∈ {n | b n = true})
        rwa [code]
      rw [← eq] at mem
      obtain ⟨p,hp⟩ := mem
      refine ⟨p,?_⟩
      change a ∈ supportMod J A (g ⁻¹' {n | d p n = true})
      rwa [hp,code]
    · rintro ⟨p,hp⟩
      exact ⟨{n | d p n = true},small p,hp⟩
  rw [spec] at many ⊢
  exact ha.compactPartitionNumber_le_total_support hf hc
    (fun p => hg {n | d p n = true} (small p)) many

theorem ADMod.katetovMap_analytic_countable_iff (ha : ADMod J A)
    (hf : FSigma J) (hk : AnalyticSet K.codes) (size : #A < compactPartitionNumber) :
    KatetovMap K (generatedMod J A) g ↔
      ∃ F : Set (Set ℕ), F.Countable ∧ F ⊆ A ∧ KatetovMap K (generatedMod J F) g := by
  constructor
  · intro hg
    have hc : (pullbackSupport J A K g).Countable := by
      by_contra many
      exact size.not_ge ((ha.compactPartitionNumber_le_pullbackSupport hf hk hg many).trans
        (mk_le_mk_of_subset pullbackSupport_subset))
    exact ⟨_,hc,pullbackSupport_subset,
      (ha.katetovMap_subfamily_iff hg pullbackSupport_subset).mpr Subset.rfl⟩
  · rintro ⟨F,_,sub,hg⟩ s hs
    obtain ⟨G,hG,hGF,h⟩ := (generatedMod_small J F (g ⁻¹' s)).mp (hg s hs)
    exact (generatedMod_small J A _).mpr ⟨G,hG,hGF.trans sub,h⟩

/-- Taking the identity reduction gives an obstruction to analyticity. -/
theorem ADMod.not_analytic_generatedMod (ha : ADMod J A) (hf : FSigma J)
    (unc : ¬ A.Countable) (size : #A < compactPartitionNumber) :
    ¬ AnalyticSet (generatedMod J A).codes := by
  intro han
  obtain ⟨F,count,sub,hg⟩ := (ha.katetovMap_analytic_countable_iff hf han size (g := id)).mp
    (fun _ h => h)
  apply unc
  apply count.mono
  intro a h
  apply (ha.katetovMap_subfamily_iff (K := generatedMod J A) (g := id)
    (fun _ h => h) sub).mp hg
  refine mem_pullbackSupport_iff.mpr ⟨a,generatedMod_mem J h,h,?_⟩
  change Positive J (a ∩ a)
  rw [inter_self]
  exact ha.1 _ h

end InfinitaryCombinatorics.MADTheory
