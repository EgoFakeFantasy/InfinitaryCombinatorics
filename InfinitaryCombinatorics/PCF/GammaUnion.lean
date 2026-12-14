import InfinitaryCombinatorics.PCF.GammaUpgrade

/-!
# Computing restricted pseudopowers and covering numbers

Eisworth, *The Pseudopower Dichotomy*, Theorems 5.1.1 and 5.2.1, Corollary 5.2.2,
Theorem 7.1.1 and Corollary 7.1.2.
The dichotomy selects one side uniformly for *all* targets before
passing to the numerical pseudopower or to the covering number.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ θ σ υ τ : Cardinal.{u}}

/-- Either the representing sets can always be made as small as
possible, or the completeness can always be raised to υ. -/
theorem gamma_spectrum_choice (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : υ.IsRegular)
    (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (hc : ∀ η, σ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    (∀ τ, GammaRepresentable μ θ σ τ ↔ GammaRepresentable μ (Order.succ μ.ord.cof) σ τ) ∨
    (∀ τ, GammaRepresentable μ θ σ τ ↔ GammaRepresentable μ θ υ τ) := by
  by_cases h : EventuallyGammaClosed μ θ σ
  · exact .inl fun _ => h.spectrum_iff hθ hr hs hhi
  by_cases small : ∀ ξ < μ, ∃ η ∈ gammaPoints μ θ σ, ξ < η ∧ η.ord.cof ≤ μ.ord.cof
  · exact .inl fun _ => spectrum_iff_of_small_cof_points hr hs hhi small
  push Not at small
  obtain ⟨ξ,hξ,hb⟩ := small
  right
  intro τ
  apply spectrum_iff_of_upgrade_points hr hr hs hu hle hlo hhi le_rfl hθ
  intro ζ hζ
  obtain ⟨η,hη,hgt⟩ := (pseudopower_dichotomy hm hθ hr (hle.trans hlo) hhi).mp
    h (max ξ ζ) (max_lt hξ hζ)
  have hl := hb η hη ((le_max_left _ _).trans_lt hgt)
  exact ⟨η,hη,(le_max_right _ _).trans_lt hgt,hη.2.2.1,
    fun ρ hρ hρυ => (hc ρ hρ hρυ).trans hl⟩

/-- Equation (5.2.1), at the level of represented cardinals. -/
theorem gamma_union_iff (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : υ.IsRegular)
    (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (hc : ∀ η, σ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    GammaRepresentable μ θ σ τ ↔
      GammaRepresentable μ (Order.succ μ.ord.cof) σ τ ∨ GammaRepresentable μ θ υ τ := by
  constructor
  · intro h
    rcases gamma_spectrum_choice hm hθ hr hs hu hle hlo hhi hc with hl | hl
    · exact .inl ((hl _).mp h)
    · exact .inr ((hl _).mp h)
  · rintro (h | h)
    · exact h.mono (Order.succ_le_iff.mpr hhi) le_rfl
    · exact h.mono le_rfl hle

/-- Equation (5.2.3), with cardinal addition. -/
theorem ppGammaStrict_add (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : υ.IsRegular)
    (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (hc : ∀ η, σ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    ppGammaStrict μ θ σ =
      ppGammaStrict μ (Order.succ μ.ord.cof) σ + ppGammaStrict μ θ υ := by
  have h := ppGammaStrict_lower hm (hle.trans hlo) (Order.lt_succ _)
  rw [add_eq_max (hm.aleph0_le.trans ((Order.lt_succ μ).le.trans h))]
  refine le_antisymm (csSup_le' ?_) (max_le
    (ppGammaStrict_mono _ (Order.succ_le_iff.mpr hhi) le_rfl) (ppGammaStrict_mono _ le_rfl hle))
  intro τ ht
  rcases (gamma_union_iff hm hθ hr hs hu hle hlo hhi hc).mp ht with hl | hl
  · exact hl.le_pp.trans (le_max_left _ _)
  · exact hl.le_pp.trans (le_max_right _ _)

/-- Translate the numerical identity to genuine strict covering
numbers when σ is uncountable. -/
theorem strictCov_add (hX : #X = μ) (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : υ.IsRegular) (hun : ℵ₀ < σ)
    (hle : σ ≤ υ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (hc : ∀ η, σ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof) :
    strictCov X μ θ σ = strictCov X μ (Order.succ μ.ord.cof) σ + strictCov X μ θ υ := by
  have hlo' := hle.trans hlo
  rw [strictCov_eq_pp hX hm hθ hr hs hun hlo' hhi,
    strictCov_eq_pp hX hm (hm.isSuccLimit.succ_lt hm.cof_ord_lt)
      (isRegular_succ (hs.aleph0_le.trans hlo')) hs hun hlo' (Order.lt_succ _),
    strictCov_eq_pp hX hm hθ hr hu (hun.trans_le hle) hlo hhi]
  exact ppGammaStrict_add hm hθ hr hs hu hle hlo hhi hc

/-- At a regular κ, initial segments cover even all <κ-sized tests. -/
theorem strictCov_regular_le {κ : Cardinal.{u}} (hr : κ.IsRegular) (hle : σ ≤ κ) :
    strictCov (Point κ) κ σ 2 ≤ κ := by
  apply (strictCov_spec hle one_lt_two).2
  refine ⟨range (Iio : Point κ → Set (Point κ)),mk_range_le.trans_eq (mk_ord_toType _),
    ?_,fun S hS => ?_⟩
  · rintro _ ⟨r,rfl⟩
    exact initial_small r
  · obtain ⟨r,hr⟩ := strict_bound hr (hS.trans_le hle) (fun x : S => x.val)
    exact ⟨{Iio r},singleton_subset_iff.mpr (mem_range_self _),by simp,
      by rw [sUnion_singleton]; exact fun x hx => hr ⟨x,hx⟩⟩

/-- The intermediate cardinals through the nth successor are regular. -/
theorem regular_to_iterate_succ (hs : σ.IsRegular) (n : ℕ)
    (hl : σ ≤ υ) (hh : υ ≤ Order.succ^[n] σ) : υ.IsRegular := by
  induction n generalizing υ with
  | zero => exact (le_antisymm hl hh) ▸ hs
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hh
    rcases hh.eq_or_lt with he | h
    · rw [he]
      exact isRegular_succ (hs.aleph0_le.trans (Function.id_le_iterate_of_id_le (fun _ => Order.le_succ _) n σ))
    · exact ih hl (Order.lt_succ_iff.mp h)

/-- Eliminate the covering side condition for any finite jump. -/
theorem finite_jump_bounds (hs : σ.IsRegular) (n : ℕ) (hb : υ ≤ Order.succ^[n] σ)
    (hlo : υ ≤ μ.ord.cof) :
    ∀ η, σ ≤ η → η < υ → strictCov (Point η) η σ 2 < μ.ord.cof :=
  fun _ hη h => (strictCov_regular_le (regular_to_iterate_succ hs n hη (h.le.trans hb))
    hη).trans_lt (h.trans_le hlo)

/-- Corollary 5.2.2: union at a finite successor jump. -/
theorem gamma_union_finite (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (n : ℕ) (hle : σ ≤ υ)
    (hb : υ ≤ Order.succ^[n] σ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    GammaRepresentable μ θ σ τ ↔
      GammaRepresentable μ (Order.succ μ.ord.cof) σ τ ∨ GammaRepresentable μ θ υ τ :=
  gamma_union_iff hm hθ hr hs (regular_to_iterate_succ hs n hle hb) hle hlo hhi
    (finite_jump_bounds hs n hb hlo)

theorem ppGammaStrict_add_finite (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (n : ℕ) (hle : σ ≤ υ)
    (hb : υ ≤ Order.succ^[n] σ) (hlo : υ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ppGammaStrict μ θ σ =
      ppGammaStrict μ (Order.succ μ.ord.cof) σ + ppGammaStrict μ θ υ :=
  ppGammaStrict_add hm hθ hr hs (regular_to_iterate_succ hs n hle hb) hle hlo hhi
    (finite_jump_bounds hs n hb hlo)

/-- Theorem 7.1.1, in the standing range θ < μ of §7.1. -/
theorem strictCov_add_succ (hX : #X = μ) (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hun : ℵ₀ < σ)
    (hlo : σ < μ.ord.cof) (hhi : μ.ord.cof < θ) :
    strictCov X μ θ σ =
      strictCov X μ (Order.succ μ.ord.cof) σ + strictCov X μ θ (Order.succ σ) :=
  strictCov_add hX hm hθ hr hs (isRegular_succ hun.le) hun (Order.lt_succ _).le
    (Order.succ_le_iff.mpr hlo) hhi
    (finite_jump_bounds hs 1 le_rfl (Order.succ_le_iff.mpr hlo))

/-- Corollary 7.1.2: cf μ lies at finite distance above σ. -/
theorem strictCov_add_cof (hX : #X = μ) (hm : μ.IsSingular) (hθ : θ < μ)
    (hr : θ.IsRegular) (hs : σ.IsRegular) (hun : ℵ₀ < σ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (n : ℕ)
    (hb : μ.ord.cof ≤ Order.succ^[n] σ) :
    strictCov X μ θ σ =
      strictCov X μ (Order.succ μ.ord.cof) σ + strictCov X μ θ μ.ord.cof :=
  strictCov_add hX hm hθ hr hs (isRegular_cof (isSuccLimit_ord hm.aleph0_le)) hun hlo
    le_rfl hhi (finite_jump_bounds hs n hb le_rfl)

/-- Finite subsets suffice even at a singular intermediate cardinal. -/
theorem strictCov_finite_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    strictCov (Point κ) κ ℵ₀ 2 ≤ κ := by
  haveI : Infinite (Point κ) := aleph0_le_mk_iff.mp (hκ.trans_eq (mk_ord_toType _).symm)
  apply (strictCov_spec hκ one_lt_two).2
  let f : Finset (Point κ) → Set (Point κ) := fun t => t
  refine ⟨range f,mk_range_le.trans_eq ((mk_finset_of_infinite _).trans (mk_ord_toType _)),
    ?_,fun S hS => ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (lt_aleph0_iff_set_finite.mpr t.finite_toSet).trans_le hκ
  · refine ⟨{S},singleton_subset_iff.mpr ?_,by simp,by simp⟩
    exact ⟨(lt_aleph0_iff_set_finite.mp hS).toFinset,Set.Finite.coe_toFinset _⟩

/-- Theorem 5.1.1: inclusive size bound θ, including θ singular. -/
theorem represented_union_iff (hm : μ.IsSingular) (hlo : μ.ord.cof ≤ θ) (hθ : θ < μ) :
    Represented μ θ τ ↔ Represented μ μ.ord.cof τ ∨ GammaRep μ θ μ.ord.cof τ := by
  have hr := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  rw [← gammaRepresentable_aleph0_iff hm hθ,← gammaRepresentable_aleph0_iff hm hm.cof_ord_lt,
    ← gammaRepresentable_succ_iff hm hθ]
  exact gamma_union_iff hm (hm.isSuccLimit.succ_lt hθ) (isRegular_succ (hr.aleph0_le.trans hlo))
    isRegular_aleph0 hr hr.aleph0_le le_rfl (hlo.trans_lt (Order.lt_succ _))
    (fun _ h h' => (strictCov_finite_le h).trans_lt h')

/-- Equation (5.1.3) for the original inclusive API. -/
theorem ppAt_add (hm : μ.IsSingular) (hlo : μ.ord.cof ≤ θ) (hθ : θ < μ) :
    ppAt μ θ = pseudopower μ + ppGamma μ θ μ.ord.cof := by
  have hr := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  rw [← ppGammaStrict_aleph0 hm hθ,← ppGammaStrict_cof hm,← ppGammaStrict_succ hm hθ]
  exact ppGammaStrict_add hm (hm.isSuccLimit.succ_lt hθ) (isRegular_succ (hr.aleph0_le.trans hlo))
    isRegular_aleph0 hr hr.aleph0_le le_rfl (hlo.trans_lt (Order.lt_succ _))
    (fun _ h h' => (strictCov_finite_le h).trans_lt h')

end InfinitaryCombinatorics.PCF
