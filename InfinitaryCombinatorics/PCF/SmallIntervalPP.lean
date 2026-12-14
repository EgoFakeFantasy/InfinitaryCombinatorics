import InfinitaryCombinatorics.PCF.SubsetPowers
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# Single-block covering and pseudopowers on a small interval

Use the exact product formula of Abraham–Magidor, *Cardinal Arithmetic*,
Theorem 5.11, to locate a singular base where the cofinality is actually
represented. This is the one-block case, not an application of a
covering theorem requiring uncountable multiplicity.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {κ μ ν τ θ M : Cardinal.{u}}

/-- One-block covers work as finite-multiplicity covers. The bound
on the support is controlled by the target, not the size of a block. -/
theorem CoverBound.ppAt_le (h : CoverBound X κ θ 2 M) (hν : ν.IsSingular)
    (hk : θ ≤ κ) (hl : κ < ν) (hu : ν ≤ #X) : ppAt ν θ ≤ M := by
  rw [← ppGammaStrict_aleph0 hν (hk.trans_lt hl)]
  obtain ⟨P,hP,hb,h⟩ := h
  have hc : CoverBound X κ θ ℵ₀ M := by
    refine ⟨P,hP,hb,fun S hs => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := h S hs
    exact ⟨F,hF,hf.trans_le (two_le_iff_one_lt.mpr one_lt_aleph0),he⟩
  exact (strictCoverBound_succ_iff.mpr hc).pp_le (Order.succ_le_iff.mpr hl) hu

/-- The entire lower spectrum matters; the base need not be |X|. -/
theorem ppAt_le_fixedSets_cof (hk : ℵ₀ ≤ κ) (hν : ν.IsSingular)
    (hl : κ < ν) (hu : ν ≤ #X) : ppAt ν κ ≤ Order.cof (FixedSets X κ) := by
  rw [fixedSets_cof hk (hl.le.trans hu)]
  exact CoverBound.ppAt_le (covSize_spec le_rfl one_lt_two).1 hν le_rfl hl hu

/-- With a small interval the actual cofinality is realized over some
singular base, by a proper ideal on at most κ many distinct regulars. -/
theorem fixedSets_cof_representation (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ρ, Order.succ κ ≤ ρ → ρ < #X → Order.succ ρ ∈ range a) :
    ∃ ν, ν.IsSingular ∧ κ < ν ∧ ν ≤ #X ∧ ν.ord.cof ≤ κ ∧
      Represented ν κ (Order.cof (FixedSets X κ)) ∧
      ppAt ν κ = Order.cof (FixedSets X κ) := by
  have hc := interval_cof_le (hx.isSuccLimit.succ_lt ht) hi hb hall
  have hj := fixedSets_cof_jump hk ht hc
  have h := (small_interval_max hk hx ht hr hi ha hb hall).1
  have hp (i) := hi.trans_lt (ha i)
  rcases ((completePossible_aleph0_iff hr).mpr h).coordinate_or_limit hr hp with
    ⟨i,he⟩ | ⟨ν,hν,hw⟩
  · exact (((hb i).trans hj).ne he).elim
  obtain ⟨i,_,hl⟩ := hν.2 _ hν.1
  have hv := hν.singular hr hp
  have hl' := (ha i).trans hl
  have hu : ν ≤ #X := by
    by_contra! h'
    obtain ⟨j,hj,_⟩ := hν.2 _ h'
    exact (hb j).not_gt hj
  have ht' := hw.mono (Order.succ_le_succ hi) le_rfl
  have hu' := ht'.le_pp
  rw [ppGammaStrict_aleph0 hv hl'] at hu'
  exact ⟨ν,hv,hl',hu,hν.cof_le.trans hi,ht'.represented,
    (ppAt_le_fixedSets_cof hk hv hl' hu).antisymm hu'⟩

/-- The one-block equality is a greatest element, not just a supremum. -/
theorem fixedSets_cof_pp_max (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ρ, Order.succ κ ≤ ρ → ρ < #X → Order.succ ρ ∈ range a) :
    IsGreatest {τ | ∃ ν, ν.IsSingular ∧ κ < ν ∧ ν ≤ #X ∧ ν.ord.cof ≤ κ ∧ ppAt ν κ = τ}
      (Order.cof (FixedSets X κ)) := by
  obtain ⟨ν,hν,hl,hu,hc,_,he⟩ := fixedSets_cof_representation hk hx ht hr hi ha hb hall
  refine ⟨⟨ν,hν,hl,hu,hc,he⟩,?_⟩
  rintro _ ⟨ρ,hρ,hρ',hle,_,rfl⟩
  exact ppAt_le_fixedSets_cof hk hρ hρ' hle

/-- If every smaller relevant pseudopower stays below |X| then the
witness localizes to |X|, and the number of coordinates drops to cf |X|. -/
theorem fixedSets_cof_pseudopower (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular)
    (ht : κ < #X) (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i < #X)
    (hall : ∀ ρ, Order.succ κ ≤ ρ → ρ < #X → Order.succ ρ ∈ range a)
    (hl : ∀ ν, ν.IsSingular → κ < ν → ν < #X → ν.ord.cof ≤ κ → ppAt ν κ < #X) :
    Represented #X (#X).ord.cof (Order.cof (FixedSets X κ)) ∧
      pseudopower #X = Order.cof (FixedSets X κ) := by
  obtain ⟨ν,hν,hk',hν',hc,hw,he⟩ := fixedSets_cof_representation hk hx ht hr hi ha hb hall
  obtain rfl | hlt := hν'.eq_or_lt
  · have hs := hx.isSuccLimit.succ_lt ht
    have hec : EventuallyGammaClosed #X (Order.succ κ) ℵ₀ := by
      refine ⟨_,hs,fun ρ hle hu hρ _ hc' => ?_⟩
      have hl' := Order.succ_le_iff.mp hle.le
      rw [ppGammaStrict_aleph0 hρ hl']
      exact hl _ hρ hl' hu (Order.lt_succ_iff.mp hc')
    have h := ((gammaRepresentable_aleph0_iff hx ht).mpr hw).reduce_closed
      hs (isRegular_succ hk) isRegular_aleph0 hec
    have h' := h.le_pp
    rw [ppGammaStrict_cof hx] at h'
    exact ⟨h.represented,((ppAt_mono hx le_rfl hc).trans_eq he).antisymm h'⟩
  exact ((hl ν hν hk' hlt hc).not_ge ((fixedSets_cof_base hk ht).trans_eq he.symm)).elim

theorem small_interval_pp_strong_limit (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular)
    (hl : (#X).IsStrongLimit) (ht : κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ρ, Order.succ κ ≤ ρ → ρ < #X → Order.succ ρ ∈ range a) :
    Represented #X (#X).ord.cof (2 ^ #X) ∧ pseudopower #X = 2 ^ #X := by
  have hc := interval_cof_le (hx.isSuccLimit.succ_lt ht) hi hb hall
  rw [← fixedSets_cof_strong_limit hx hl hc ht]
  exact fixedSets_cof_pseudopower hk hx ht hr hi ha hb hall fun _ hν _ hu hc' =>
    (ppAt_bounds hν hc').2.trans_lt (power_lt_limit hl hu ht)

/-- Shelah, Sh:420, Theorem 6.3(1), on this interval. The spectral
bound bypasses any separate power-set arithmetic assumptions. -/
theorem ShelahStrong.small_interval (h : ShelahStrong.{u})
    (hk : ℵ₀ ≤ κ) (hx : (#X).IsSingular) (ht : κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ρ, Order.succ κ ≤ ρ → ρ < #X → Order.succ ρ ∈ range a) :
    Order.cof (FixedSets X κ) = Order.succ #X := by
  have hc := interval_cof_le (hx.isSuccLimit.succ_lt ht) hi hb hall
  exact (h.possible_le_succ hr (fun i => hi.trans_lt (ha i)) (fun i => (hb i).le)
    (small_interval_max hk hx ht hr hi ha hb hall).1).antisymm
      (Order.succ_le_iff.mpr (fixedSets_cof_jump hk ht hc))

end InfinitaryCombinatorics.PCF
