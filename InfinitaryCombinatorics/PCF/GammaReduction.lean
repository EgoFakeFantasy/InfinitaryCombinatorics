import InfinitaryCombinatorics.PCF.SizeReduction

/-!
# Shrinking Γ-representations to the cofinality of the base

Eisworth, *The Pseudopower Dichotomy*, Theorem 3.2.1, Corollary 4.1.2
and Proposition 4.2.2. The strict size cutoff for representations on
cf μ coordinates is (cf μ)⁺.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ θ σ τ ν ξ : Cardinal.{u}}

/-- Cut away an arbitrary bounded initial segment of a normalized
representation. The resulting complete cofinality is still maximal
for the ordinary spectrum. -/
theorem GammaRepresentable.tail_product (h : GammaRepresentable μ θ σ τ)
    (hξ : ξ < μ) :
    ∃ (I : Type u) (a : I → Cardinal.{u}), #I < θ ∧ Function.Injective a ∧
      (∀ i, (a i).IsRegular) ∧ (∀ i, ξ < a i) ∧ (∀ i, a i < μ) ∧
      CompletePossible a σ τ ∧ IsGreatest {ν | Possible a ν} τ := by
  obtain ⟨_,_,ht,I,a,J,hi,hin,hr,hp,hb,hj,hc,he,htcf,hm⟩ := h
  let T := {i | ξ < a i}
  obtain ⟨hk,hk'⟩ := restrict_tcf hr hj ht htcf (S := T) (he ξ hξ)
  have hr' (i : T) := hr i.val
  refine ⟨T,fun i => a i.val,(mk_set_le T).trans_lt hi,hin.comp Subtype.val_injective,
    hr',fun i => i.property,fun i => hb i.val,⟨ht,_,hk,complete_restrict hc T,hk'⟩,
    possible_of_tcf hr' hk ht hk',?_⟩
  exact fun _ hv => hm.2 (possible_of_possible hr (fun i => (mk_set_le T).trans_lt (hp i))
    (fun i : T => possible_coordinate a hr i.val) hv)

/-- The threshold of eventual closure can be chosen strictly above θ. -/
theorem EventuallyGammaClosed.cut (h : EventuallyGammaClosed μ θ σ) (hm : μ.IsSingular)
    (ht : θ < μ) (hr : θ.IsRegular) :
    ∃ ξ, θ < ξ ∧ GammaInaccessibleBeyond μ θ σ ξ := by
  obtain ⟨ξ,hξ,h⟩ := h
  let η := max (Order.succ θ) ξ
  have he : θ < η := (Order.lt_succ _).trans_le (le_max_left _ _)
  have hh : GammaClosedBeyond μ θ σ η :=
    ⟨max_lt (hm.isSuccLimit.succ_lt ht) hξ,fun _ hl =>
      h _ ((le_max_right _ _).trans_lt hl)⟩
  exact ⟨η,he,hh.inaccessible hr he.le⟩

/-- A complete cofinality on a bounded piece above the threshold stays
in the same open interval. -/
theorem GammaInaccessibleBeyond.local_bounds (h : GammaInaccessibleBeyond μ θ σ ξ)
    {I : Type u} {a : I → Cardinal.{u}} (hl : θ ≤ ξ) (hi : #I < θ)
    (hr : ∀ i, (a i).IsRegular) {S : Set I}
    (hmin : ∀ i ∈ S, ξ < a i) (hmax : ∃ L < μ, ∀ i ∈ S, a i ≤ L)
    (hw : CompleteOn a S σ τ) : ξ < τ ∧ τ < μ := by
  have h' := (completePossible_restrict_iff hr S).mpr hw
  obtain ⟨i,hle⟩ := (h'.possible fun _ => hr _).lower (fun _ => hr _)
  exact ⟨(hmin _ i.property).trans_le hle,h.completeOn_lt hl hi hr hmin hmax hw⟩

/-- Eisworth 3.2.1, forward direction. The actual reduced ideal is
shown to contain the bounded ideal. It need not equal that ideal. -/
theorem GammaRepresentable.reduce_closed (h : GammaRepresentable μ θ σ τ)
    (hθ : θ < μ) (hrθ : θ.IsRegular) (hs : σ.IsRegular)
    (hc : EventuallyGammaClosed μ θ σ) :
    GammaRepresentable μ (Order.succ μ.ord.cof) σ τ := by
  obtain ⟨ξ,hξ,hg⟩ := hc.cut h.1 hθ hrθ
  obtain ⟨I,a,hi,_,hr,hmin,hmax,ht,hm⟩ := h.tail_product hg.1
  obtain ⟨R,c,hc,hf,_⟩ := singular_factors h.1
  let S (r : R) := {i | a i < c r}
  have hcov (i : I) : ∃ r, i ∈ S r := by
    obtain ⟨r,h'⟩ := hf.tend _ (hmax i)
    exact ⟨r,h' r le_rfl⟩
  have hb (r : R) (ν) (hv : CompleteOn a (S r) σ ν) : ξ < ν ∧ ν < μ :=
    hg.local_bounds hξ.le hi hr (fun i _ => hmin i)
      ⟨_,hf.below r,fun _ h' => LT.lt.le h'⟩ hv
  obtain ⟨Y,d,hy,hd,hrep,hw,h'⟩ := complete_size_reduction hr
    (fun i => hi.trans (hξ.trans (hmin i))) hs ht (fun _ hv => hm.2 hv)
    S hcov (fun r hv => h.2.1.not_ge (hb r τ hv).2.le)
  have hd' (y : Y) : (d y).IsRegular ∧ ξ < d y ∧ d y < μ := by
    obtain ⟨r,hyr⟩ := hrep y
    exact ⟨hyr.1,hb r _ hyr⟩
  have hco := h.cof_bounds.2
  have hsize := hy.trans_eq hc
  obtain ⟨ht',J,hj,hjσ,htcf⟩ := hw
  have he := hg.tails hξ.le (hsize.trans_lt hco) (fun y => (hd' y).1) (fun y => (hd' y).2.1)
    hjσ h.2.1.le ht' htcf
  exact ⟨h.1,h.2.1,ht',Y,d,J,Order.lt_succ_iff.mpr hsize,hd,
    fun y => (hd' y).1,fun y => hsize.trans_lt (hco.trans (hξ.trans (hd' y).2.1)),
    fun y => (hd' y).2.2,hj,hjσ,he,htcf,h'⟩

/-- Equality of the spectra, not merely their suprema. -/
theorem EventuallyGammaClosed.spectrum_iff (h : EventuallyGammaClosed μ θ σ)
    (hθ : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular) (hhi : μ.ord.cof < θ) :
    GammaRepresentable μ θ σ τ ↔ GammaRepresentable μ (Order.succ μ.ord.cof) σ τ :=
  ⟨fun ht => ht.reduce_closed hθ hr hs h,
   fun ht => ht.mono (Order.succ_le_iff.mpr hhi) le_rfl⟩

theorem EventuallyGammaClosed.pp_eq (h : EventuallyGammaClosed μ θ σ)
    (hθ : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular) (hhi : μ.ord.cof < θ) :
    ppGammaStrict μ θ σ = ppGammaStrict μ (Order.succ μ.ord.cof) σ := by
  unfold ppGammaStrict
  congr 1
  ext τ
  exact h.spectrum_iff hθ hr hs hhi

/-- Eisworth 4.1.2. Strict inequality forces unboundedly many closed
bases with exactly the same pseudopower. -/
theorem unbounded_gammaPoints_of_pp_lt (hm : μ.IsSingular)
    (hθ : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (hlt : ppGammaStrict μ (Order.succ μ.ord.cof) σ < ppGammaStrict μ θ σ) :
    ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η ∧
      ppGammaStrict μ θ σ = ppGammaStrict η θ σ := by
  have hn : ¬EventuallyGammaClosed μ θ σ := fun h => hlt.ne' (h.pp_eq hθ hr hs hhi)
  intro ξ hξ
  obtain ⟨η,hη,hle⟩ := (pseudopower_dichotomy hm hθ hr hlo hhi).mp hn ξ hξ
  exact ⟨η,hη,hle,ppGammaStrict_eq_of_mem_gammaPoints hm hlo hhi hη⟩

/-- Eisworth 4.2.2. Small-cofinality points of the dichotomy suffice
for the same spectrum equality, without closure at μ itself. -/
theorem spectrum_iff_of_small_cof_points (hr : θ.IsRegular) (hs : σ.IsRegular)
    (hhi : μ.ord.cof < θ)
    (hu : ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η ∧ η.ord.cof ≤ μ.ord.cof) :
    GammaRepresentable μ θ σ τ ↔ GammaRepresentable μ (Order.succ μ.ord.cof) σ τ := by
  refine ⟨?_,fun ht => ht.mono (Order.succ_le_iff.mpr hhi) le_rfl⟩
  intro h
  obtain ⟨hlo,_⟩ := h.cof_bounds
  apply GammaRepresentable.continuous h.1 (Order.succ_le_iff.mpr h.1.cof_ord_lt)
    (isRegular_succ (hs.aleph0_le.trans hlo)) hlo (Order.lt_succ _) h.2.2.1 h.2.1
  intro ξ hξ
  obtain ⟨η,⟨_,_,_,hθ,hη,hc,he⟩,hl,hco⟩ := hu ξ hξ
  exact ⟨η,hη,hl,(((he _).mp h).2.reduce_closed hθ hr hs hc).mono
    (Order.succ_le_succ hco) le_rfl⟩

end InfinitaryCombinatorics.PCF
