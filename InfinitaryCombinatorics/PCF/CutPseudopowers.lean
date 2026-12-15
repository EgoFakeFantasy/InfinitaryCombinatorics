import InfinitaryCombinatorics.PCF.CofinalCutSequence
import InfinitaryCombinatorics.PCF.ClosedSegments

/-!
# The continuous pseudopower alternatives

Shelah, Sh:E12, 6.13 (not the subsequent Note 6.13). No cofinality
comparison between θ and the length of the sequence is imposed.
In case (b) the inclusive width changes with the cofinality of each
individual index; in case (a) the upper endpoint can be any later
member of the constructed sequence.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {L θ μ : Cardinal.{u}}

/-- Passage to an accumulation point of large pseudopowers.
Use each regular target below L separately, without assuming
that the supremum at any earlier base is attained. -/
theorem ppAt_limit_lower (hm : μ.IsSingular) (hl : μ < L)
    (hL : Order.IsSuccLimit L) (ht : θ < μ) (hc : μ.ord.cof ≤ θ)
    (h : ∀ ξ < μ, ∃ η < μ, ξ < η ∧ η.IsSingular ∧ θ < η ∧ L ≤ ppAt η θ) :
    L ≤ ppAt μ θ := by
  have hω := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  rw [← ppGammaStrict_aleph0 hm ht]
  by_contra! hx
  let ν := max μ (ppGammaStrict μ (Order.succ θ) ℵ₀)
  have hv := hL.succ_lt (max_lt hl hx)
  have hr := isRegular_succ (hm.aleph0_le.trans (le_max_left _ _ : μ ≤ ν))
  have hν : μ < Order.succ ν := Order.lt_succ_of_le (le_max_left _ _)
  apply (Order.lt_succ_of_le (le_max_right μ (ppGammaStrict μ (Order.succ θ) ℵ₀))).not_ge
  apply GammaRepresentable.le_pp
  refine GammaRepresentable.continuous hm (Order.succ_le_iff.mpr ht)
    (isRegular_succ (hω.trans hc)) hω (Order.lt_succ_iff.mpr hc) hr hν ?_
  intro ξ hξ
  obtain ⟨η,hη,hξη,hs,hθη,hpp⟩ := h ξ hξ
  exact ⟨η,hη,hξη,GammaRepresentable.of_lt_pp hr (hη.trans hν)
    (hv.trans_le (hpp.trans_eq (ppGammaStrict_aleph0 hs hθη).symm))⟩

/-- In the non-closed case we get the large alternative along an
entire continuous cofinal sequence. The width is θ + cf(i) at i,
not the larger uniform bound θ + cf(L). -/
theorem large_pp_sequence (hL : L.IsSingular) (hu : ℵ₀ < L.ord.cof)
    (hθ : ℵ₀ ≤ θ) (ht : θ < L)
    (hn : ¬ EventuallyGammaClosed L (Order.succ θ) ℵ₀) :
    ∃ c : Point L.ord.cof → Cardinal.{u}, StrictMono c ∧ ContinuousBelow c ∧
      (∀ i, max θ L.ord.cof < c i ∧ c i < L) ∧ (∀ ξ < L, ∃ i, ξ < c i) ∧
      ∀ i, (c i).IsSingular ∧ L ≤ ppAt (c i) (θ + Order.cof (Iio i)) := by
  let ρ := max θ L.ord.cof
  have hr : ρ < L := max_lt ht hL.cof_ord_lt
  let P (η : Cardinal.{u}) := ρ < η ∧ η.IsSingular ∧ η.ord.cof ≤ θ ∧ L ≤ ppAt η θ
  have hP (ξ) (hξ : ξ < L) : ∃ η < L, ξ < η ∧ P η := by
    have hb := hL.isSuccLimit.succ_lt (max_lt hξ hr)
    obtain ⟨η,hs,_,hc,hg,hb',_,h⟩ := exists_gammaClosedBeyond hn (isRegular_succ hθ) hb
      (Order.succ_le_succ ((le_max_left _ _).trans (le_max_right ξ ρ)))
    refine ⟨η,hb',(Order.lt_succ_of_le (le_max_left _ _)).trans hg,
      (Order.lt_succ_of_le (le_max_right _ _)).trans hg,hs,Order.lt_succ_iff.mp hc,?_⟩
    exact h.trans_eq (ppGammaStrict_aleph0 hs ((le_max_left θ L.ord.cof).trans_lt
      ((Order.lt_succ_of_le (le_max_right _ _)).trans hg)))
  obtain ⟨c,hg,hc,hb,he,hcuts⟩ := cofinal_cut_sequence hL hr hP
  refine ⟨c,hg,hc,hb,he,?_⟩
  intro i
  rw [add_eq_max hθ]
  have hwidth : max θ (Order.cof (Iio i)) ≤ ρ :=
    max_le_max le_rfl ((Order.cof_le_cardinalMk _).trans (initial_small i).le)
  rcases hcuts i with ⟨_,hs,hco,hpp⟩ | ⟨hi,hlim⟩
  · exact ⟨hs,hpp.trans (ppAt_mono hs hco (le_max_left _ _))⟩
  have hs := hc.singular hg hi hu ((le_max_right _ _).trans_lt (hb i).1)
  refine ⟨hs,ppAt_limit_lower hs (hb i).2 hL.isSuccLimit (hwidth.trans_lt (hb i).1)
    ((hc.cof_le_at hg hi hs.pos).trans (le_max_right _ _)) ?_⟩
  intro ξ hξ
  obtain ⟨η,hη,hξη,hlo,hs',hco,hpp⟩ := hlim _ hξ
  exact ⟨η,hη,hξη,hs',hwidth.trans_lt hlo,hpp.trans (ppAt_mono hs' hco (le_max_left _ _))⟩

/-- Shelah's continuous sequence alternatives, Sh:E12, 6.13.
All cardinals strictly between two endpoints are allowed in (a):
the cofinality test itself implies singularity. -/
theorem continuous_pp_alternatives (hL : L.IsSingular) (hu : ℵ₀ < L.ord.cof) (ht : θ < L) :
    ∃ c : Point L.ord.cof → Cardinal.{u}, StrictMono c ∧ ContinuousBelow c ∧
      (∀ i, max θ L.ord.cof < c i ∧ c i < L) ∧ (∀ ξ < L, ∃ i, ξ < c i) ∧
      ((∀ i j, i < j → ∀ η, c i < η → η < c j → η.ord.cof ≤ θ → ppAt η θ < c j) ∨
       (∀ i, (c i).IsSingular ∧ L ≤ ppAt (c i) (θ + Order.cof (Iio i)))) := by
  let ρ := max θ L.ord.cof
  have hr : ρ < L := max_lt ht hL.cof_ord_lt
  by_cases hθ : ℵ₀ ≤ θ
  · by_cases hh : EventuallyGammaClosed L (Order.succ θ) ℵ₀
    · obtain ⟨ξ,hξ,h⟩ := hh
      let σ := max (Order.succ ρ) ξ
      have hs : σ < L := max_lt (hL.isSuccLimit.succ_lt hr) hξ
      have hσ : ρ < σ := (Order.lt_succ _).trans_le (le_max_left _ _)
      have h' : GammaClosedBeyond L (Order.succ θ) ℵ₀ σ := ⟨hs,
        fun η hη => h η ((le_max_right _ _).trans_lt hη)⟩
      have he := h'.cofinal hL.isSuccLimit hu (isRegular_succ hθ)
        (Order.succ_le_iff.mpr ((le_max_left _ _).trans_lt hσ))
      obtain ⟨c,hg,hc,hb,hco,hcuts⟩ := cofinal_cut_sequence hL hs he
      refine ⟨c,hg,hc,fun i => ⟨hσ.trans (hb i).1,(hb i).2⟩,hco,Or.inl ?_⟩
      intro i j _ η hi hj hη
      have hcl : GammaClosedBeyond (c j) (Order.succ θ) ℵ₀ σ :=
        (hcuts j).elim id (fun hq => gammaClosedBeyond_of_limit (hb j).1 hq.2)
      have hθη := (le_max_left θ L.ord.cof).trans_lt (hσ.trans ((hb i).1.trans hi))
      have hsη : η.IsSingular := ⟨hθ.trans hθη.le,(hη.trans_lt hθη).ne⟩
      exact (ppGammaStrict_aleph0 hsη hθη).symm.trans_lt (hcl.2 η ((hb i).1.trans hi)
        hj hsη (isRegular_cof (isSuccLimit_ord hsη.aleph0_le)).aleph0_le
        (Order.lt_succ_iff.mpr hη))
    obtain ⟨c,hg,hc,hb,he,h⟩ := large_pp_sequence hL hu hθ ht hh
    exact ⟨c,hg,hc,hb,he,Or.inr h⟩
  have hP : ∀ ξ < L, ∃ ν < L, ξ < ν ∧ True :=
    fun _ hξ => ⟨_,hL.isSuccLimit.succ_lt hξ,Order.lt_succ _,trivial⟩
  obtain ⟨c,hg,hc,hb,he,_⟩ := cofinal_cut_sequence hL hr hP
  refine ⟨c,hg,hc,hb,he,Or.inl ?_⟩
  intro i j _ η hi _ hη
  have hω := (hu.trans ((le_max_right _ _).trans_lt (hb i).1)).trans hi
  exact (hθ ((isRegular_cof (isSuccLimit_ord hω.le)).aleph0_le.trans hη)).elim

end InfinitaryCombinatorics.PCF
