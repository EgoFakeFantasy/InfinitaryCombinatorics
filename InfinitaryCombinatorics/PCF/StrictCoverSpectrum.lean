import InfinitaryCombinatorics.PCF.StrictCovPP

/-!
# Strict covering numbers across an interval of singular bases

The covering theorem used in Gitik and Shelah, *More on simple forcing
notions and forcings with ideals*, Theorem C, with uncountable regular σ.
Here the size of the blocks is strictly below κ, even when κ is a
limit cardinal. Neither the block cutoff κ nor the test cutoff θ has to be regular.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y : Type u} {κ μ θ σ ρ M : Cardinal.{u}}

/-- Pull a family of blocks back along an injection. -/
theorem StrictCoverBound.of_embedding (h : StrictCoverBound Y κ θ σ M) (f : X ↪ Y) :
    StrictCoverBound X κ θ σ M := by
  obtain ⟨P,hP,hb,hc⟩ := h
  refine ⟨(fun D => f ⁻¹' D) '' P,mk_image_le.trans hP,?_,fun S hS => ?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact (mk_preimage_of_injective f D f.injective).trans_lt (hb D hD)
  · obtain ⟨F,hF,hf,h⟩ := hc (f '' S) (mk_image_le.trans_lt hS)
    refine ⟨(fun D => f ⁻¹' D) '' F,image_mono hF,mk_image_le.trans_lt hf,fun x hx => ?_⟩
    obtain ⟨D,hD,hd⟩ := mem_sUnion.mp (h (mem_image_of_mem _ hx))
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hD,hd⟩

/-- Replace each old block of size at most κ by its own strictly
smaller family. Regularity of σ, not of κ, controls the final union. -/
theorem StrictCoverBound.refine (h : StrictCoverBound X (Order.succ κ) θ σ M)
    (hc : StrictCoverBound (Point κ) κ θ σ M) (hs : σ.IsRegular) (hm : ℵ₀ ≤ M) :
    StrictCoverBound X κ θ σ M := by
  classical
  obtain ⟨P,hP,hb,hcov⟩ := h
  have localCover (C : P) : StrictCoverBound C.val κ θ σ M := by
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp
      ((Order.lt_succ_iff.mp (hb C.val C.property)).trans_eq (mk_ord_toType κ).symm)
    exact hc.of_embedding f
  unfold StrictCoverBound at localCover
  choose Q hq hd ht using localCover
  let g (C : P) (D : Set C.val) := Subtype.val '' D
  refine ⟨⋃ C, g C '' Q C,union_size hm hP (fun C => mk_image_le.trans (hq C)),?_,
    fun S hS => ?_⟩
  · intro D hD
    obtain ⟨C,⟨B,hB,rfl⟩⟩ := mem_iUnion.mp hD
    exact mk_image_le.trans_lt (hd C B hB)
  · obtain ⟨F,hF,hf,h⟩ := hcov S hS
    let c (D : F) : P := ⟨D.val,hF D.property⟩
    choose G hG hg hs' using fun D : F =>
      ht (c D) (Subtype.val ⁻¹' S) ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt hS)
    refine ⟨⋃ D : F, g (c D) '' G D,iUnion_subset fun D =>
      (image_mono (hG D)).trans (subset_iUnion (fun C => g C '' Q C) (c D)),
      (card_iUnion_lt_iff_forall_of_isRegular hs hf).mpr (fun D => mk_image_le.trans_lt (hg D)),
      fun x hx => ?_⟩
    obtain ⟨D,hD,hd⟩ := mem_sUnion.mp (h hx)
    obtain ⟨B,hB,hxB⟩ := mem_sUnion.mp (hs' ⟨D,hD⟩ (a := ⟨x,hd⟩) hx)
    exact mem_sUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨D,hD⟩,mem_image_of_mem _ hB⟩,⟨_,hxB,rfl⟩⟩

/-- When the cofinality of κ is outside [σ,θ), initial segments suffice. -/
theorem strictCoverBound_initial (hk : ℵ₀ ≤ κ) (hs : 1 < σ) (hm : κ ≤ M)
    (hout : κ.ord.cof < σ ∨ θ ≤ κ.ord.cof) :
    StrictCoverBound (Point κ) κ θ σ M := by
  refine ⟨range (Iic : Point κ → Set (Point κ)),mk_range_le.trans ((mk_ord_toType κ).trans_le hm),
    ?_,fun S hS => ?_⟩
  · rintro _ ⟨x,rfl⟩
    have h : Iic x ⊆ insert x (Iio x) := fun y hy => le_iff_eq_or_lt.mp hy
    exact (mk_le_mk_of_subset h).trans_lt <| mk_insert_le.trans_lt (add_one_lt_of_lt hk (initial_small x))
  · rcases hout with h | h
    · obtain ⟨T,hT,ht⟩ := Order.exists_cof_eq (Point κ)
      refine ⟨Iic '' T,image_subset_range _ _,
        mk_image_le.trans_lt ((ht.trans (Ordinal.cof_toType _)).trans_lt h),fun x _ => ?_⟩
      obtain ⟨y,hy,hxy⟩ := hT x
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hy,hxy⟩
    · have hn : ¬IsCofinal S := fun hc =>
        hS.not_ge (h.trans ((Ordinal.cof_toType _).symm.trans_le (Order.cof_le hc)))
      unfold IsCofinal at hn
      push Not at hn
      obtain ⟨x,hx⟩ := hn
      refine ⟨{Iic x},singleton_subset_iff.mpr (mem_range_self _),by simpa using hs,?_⟩
      rw [sUnion_singleton]
      exact fun y hy => (hx y hy).le

/-- Monotonicity in the size of tests, with no regularity required. -/
theorem strictCov_mono (hle : ρ ≤ θ) (ht : θ ≤ κ) (hs : 1 < σ) :
    strictCov X κ ρ σ ≤ strictCov X κ θ σ := by
  obtain ⟨P,hP,hb,hc⟩ := (strictCov_spec (X := X) ht hs).1
  exact (strictCov_spec (hle.trans ht) hs).2
    ⟨P,hP,hb,fun S hS => hc S (hS.trans_le hle)⟩

/-- At singular test cutoffs the values at regular smaller cutoffs
control the whole cover. No single regular cutoff is assumed cofinal. -/
theorem strictCov_le_of_regular (ht : θ ≤ κ) (hs : 1 < σ) (hin : ℵ₀ ≤ M)
    (hm : θ ≤ M) (hle : ℵ₀ < θ)
    (hb : ∀ ρ, ρ.IsRegular → ρ ≤ θ → strictCov X κ ρ σ ≤ M) :
    strictCov X κ θ σ ≤ M := by
  let f (i : Point θ) := (Ordinal.ToType.mk.symm i).val.card
  let g (i : Point θ) := Order.succ (max ℵ₀ (f i))
  have hg (i) : g i ≤ θ :=
    Order.succ_le_iff.mpr (max_lt hle (lt_ord.mp (Ordinal.ToType.mk.symm i).property))
  have hr (i) : (g i).IsRegular := isRegular_succ (le_max_left _ _)
  have cov (i) : StrictCoverBound X κ (g i) σ M := by
    obtain ⟨P,hP,hb',hc⟩ := (strictCov_spec (X := X) ((hg i).trans ht) hs).1
    exact ⟨P,hP.trans (hb _ (hr i) (hg i)),hb',hc⟩
  unfold StrictCoverBound at cov
  choose P hP hD hc using cov
  apply (strictCov_spec ht hs).2
  refine ⟨⋃ i, P i,union_size hin ((mk_ord_toType θ).trans_le hm) hP,?_,fun S hS => ?_⟩
  · intro C hC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hC
    exact hD i C hi
  · let i : Point θ := Ordinal.ToType.mk ⟨(#S).ord,ord_lt_ord.mpr hS⟩
    have hsi : #S < g i := Order.lt_succ_iff.mpr
      ((show #S = f i by simp [f,i]).trans_le (le_max_right _ _))
    obtain ⟨F,hF,hf,h⟩ := hc i S hsi
    exact ⟨F,hF.trans (subset_iUnion _ i),hf,h⟩

/-- At the lower endpoint itself, the only nontrivial case is the
singular cov versus pp theorem. -/
theorem strictCoverBound_endpoint_regular (ht : θ < κ) (hr : θ.IsRegular)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hm : κ ≤ M)
    (hp : κ.IsSingular → σ ≤ κ.ord.cof → κ.ord.cof < θ → ppGammaStrict κ θ σ ≤ M) :
    StrictCoverBound (Point κ) κ θ σ M := by
  have hk := hr.aleph0_le.trans ht.le
  have h1 := one_lt_aleph0.trans hu
  by_cases h : κ.ord.cof < σ ∨ θ ≤ κ.ord.cof
  · exact strictCoverBound_initial hk h1 hm h
  push Not at h
  have hsing : κ.IsSingular := ⟨hk,(h.2.trans ht).ne⟩
  obtain ⟨P,hP,hb,hc⟩ := (strictCov_spec (X := Point κ) ht.le h1).1
  rw [strictCov_eq_pp (mk_ord_toType _) hsing ht hr hs hu h.1 h.2] at hP
  exact ⟨P,hP.trans (hp hsing h.1 h.2),hb,hc⟩

/-- The endpoint transfer also works for an arbitrary test cutoff θ. -/
theorem strictCoverBound_endpoint (ht : θ < κ) (hk : ℵ₀ ≤ κ)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hm : κ ≤ M)
    (hp : κ.IsSingular → σ ≤ κ.ord.cof → κ.ord.cof < θ → ppGammaStrict κ θ σ ≤ M) :
    StrictCoverBound (Point κ) κ θ σ M := by
  have h1 := one_lt_aleph0.trans hu
  rcases le_or_gt θ ℵ₀ with h | h
  · exact strictCoverBound_initial hk h1 hm
      (.inr (h.trans (isRegular_cof (isSuccLimit_ord hk)).aleph0_le))
  have hl : strictCov (Point κ) κ θ σ ≤ M := by
    apply strictCov_le_of_regular ht.le h1 (hk.trans hm) (ht.le.trans hm) h
    intro ρ hr hρ
    apply (strictCov_spec (hρ.trans ht.le) h1).2
    exact strictCoverBound_endpoint_regular (hρ.trans_lt ht) hr hs hu hm
      (fun hn hlo hhi => (ppGammaStrict_mono _ hρ le_rfl).trans (hp hn hlo (hhi.trans_le hρ)))
  obtain ⟨P,hP,hb,hc⟩ := (strictCov_spec (X := Point κ) ht.le h1).1
  exact ⟨P,hP.trans hl,hb,hc⟩

/-- The strict interval form of the covering theorem. The spectrum
starts at κ (not κ⁺) and includes the upper endpoint #X. -/
theorem strictCoverBound_iff_interval (ht : θ < κ) (hk : ℵ₀ ≤ κ) (h1 : 1 < θ)
    (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    StrictCoverBound X κ θ σ M ↔ #X ≤ M ∧
      ∀ ν, κ ≤ ν → ν ≤ #X → ν.IsSingular → σ ≤ ν.ord.cof → ν.ord.cof < θ →
        ppGammaStrict ν θ σ ≤ M := by
  constructor
  · intro h
    refine ⟨?_,fun _ hν hν' _ _ _ => h.pp_le hν hν'⟩
    have hc : CoverBound X κ 1 σ M := by
      obtain ⟨P,hP,hb,hc⟩ := h
      exact ⟨P,hP,fun C hC => (hb C hC).le,
        fun S hS => hc S (hS.trans_lt h1)⟩
    exact hc.base hk hl le_rfl
  · rintro ⟨hm,hp⟩
    have hM := hk.trans (hl.le.trans hm)
    refine StrictCoverBound.refine ?_
      (strictCoverBound_endpoint ht hk hs hu (hl.le.trans hm) (hp _ le_rfl hl.le)) hs hM
    apply strictCoverBound_of_smaller hM (ht.le.trans (hl.le.trans hm))
    intro ρ hρ
    apply cover_of_gamma hk (hρ.trans ht).le hl hs hu hm
    intro ν hν hν' τ h
    obtain ⟨hlo,hhi⟩ := h.cof_bounds
    have hsing : ν.IsSingular := ⟨hk.trans hν.le,(hhi.trans_lt (hρ.trans (ht.trans hν))).ne⟩
    exact (h.representable hsing hρ (hρ.trans (ht.trans hν))).le_pp.trans
      (hp ν hν.le hν' hsing hlo (hhi.trans_lt hρ))

theorem strictCov_le_iff_interval (ht : θ < κ) (hk : ℵ₀ ≤ κ) (h1 : 1 < θ)
    (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    strictCov X κ θ σ ≤ M ↔ #X ≤ M ∧
      ∀ ν, κ ≤ ν → ν ≤ #X → ν.IsSingular → σ ≤ ν.ord.cof → ν.ord.cof < θ →
        ppGammaStrict ν θ σ ≤ M := by
  have he := strictCoverBound_iff_interval (M := M) ht hk h1 hl hs hu
  have hc := strictCov_spec (X := X) ht.le (one_lt_aleph0.trans hu)
  refine ⟨fun h => he.mp ?_, fun h => hc.2 (he.mpr h)⟩
  obtain ⟨P,hP,hb,hcov⟩ := hc.1
  exact ⟨P,hP.trans h,hb,hcov⟩

/-- Both block and test cutoffs are strict. -/
theorem strictCov_eq_interval (ht : θ < κ) (hk : ℵ₀ ≤ κ) (h1 : 1 < θ)
    (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    strictCov X κ θ σ = #X + sSup {M | ∃ ν, κ ≤ ν ∧ ν ≤ #X ∧ ν.IsSingular ∧
      σ ≤ ν.ord.cof ∧ ν.ord.cof < θ ∧ M = ppGammaStrict ν θ σ} := by
  have h := (strictCov_le_iff_interval ht hk h1 hl hs hu).mp le_rfl
  let S := {M | ∃ ν, κ ≤ ν ∧ ν ≤ #X ∧ ν.IsSingular ∧ σ ≤ ν.ord.cof ∧
    ν.ord.cof < θ ∧ M = ppGammaStrict ν θ σ}
  have hb : strictCov X κ θ σ ∈ upperBounds S := by
    rintro _ ⟨ν,hν,hX,hn,ho,hi,rfl⟩
    exact h.2 ν hν hX hn ho hi
  rw [add_eq_max (hk.trans hl.le)]
  refine le_antisymm ((strictCov_le_iff_interval ht hk h1 hl hs hu).mpr
    ⟨le_max_left _ _,?_⟩) (max_le h.1 (csSup_le' hb))
  intro ν hν hX hn ho hi
  exact (le_csSup (s := S) ⟨_,hb⟩ ⟨ν,hν,hX,hn,ho,hi,rfl⟩).trans (le_max_right _ _)

end InfinitaryCombinatorics.PCF
