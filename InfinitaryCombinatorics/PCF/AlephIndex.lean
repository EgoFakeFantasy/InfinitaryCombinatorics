import InfinitaryCombinatorics.PCF.AlephSpectrum

/-!
# Aleph-index bounds from small-support spectra

Abraham–Magidor, *Cardinal Arithmetic*, Theorems 5.12, 5.13 and
the exercise following them. Code each value by a list of regulars
and a jump set, not an arbitrary ultrafilter on the list. This also
bounds pseudopowers of smaller bases when the index is larger than
the size of the support.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ μ ν τ θ Λ : Cardinal.{u}} {α : Ordinal.{u}}

/-- Count an interval of regulars by coding just its successors. -/
theorem regular_interval_index {X : Type u} (h : ℵ₀ ≤ Λ) (hα : α.card ≤ Λ)
    (hx : #X ≤ Λ) (R : X → Cardinal.{u} → Prop)
    (hu : ∀ x ρ σ, R x ρ → R x σ → ρ = σ)
    (hR : ∀ ρ, ρ.IsRegular → ℵ_ α < ρ → ρ < θ → ∃ x, R x ρ) :
    θ < ℵ_ (Order.succ Λ).ord := by
  by_contra! hn
  let s := Order.succ Λ
  have hs : ℵ₀ ≤ s := h.trans (Order.le_succ _)
  let g (i : Point s) := α + (Ordinal.ToType.mk.symm i).val
  have hg : StrictMono g := by
    intro i j hij
    exact add_lt_add_right (show (Ordinal.ToType.mk.symm i).val <
      (Ordinal.ToType.mk.symm j).val from Ordinal.ToType.mk.symm.strictMono hij) _
  let f (i : Point s) := Order.succ (ℵ_ (g i))
  have hf : StrictMono f := fun _ _ hlt => Order.succ_lt_succ (aleph_lt_aleph.mpr (hg hlt))
  have hd (i) : ∃ x, R x (f i) := by
    have hg' : g i < s.ord := by
      rw [lt_ord]
      unfold g
      rw [Ordinal.card_add]
      exact add_lt_of_lt hs (hα.trans_lt (Order.lt_succ _))
        (lt_ord.mp (Ordinal.ToType.mk.symm i).property)
    apply hR _ (isRegular_succ (aleph0_le_aleph _))
    · exact (aleph_le_aleph.mpr (show α ≤ g i from le_self_add)).trans_lt (Order.lt_succ _)
    rw [succ_aleph]
    exact (aleph_lt_aleph.mpr ((isSuccLimit_ord hs).succ_lt hg')).trans_le hn
  choose w hw using hd
  have hw' : Function.Injective w := by
    intro i j he
    apply hf.injective
    exact hu _ _ _ (hw i) (he.symm ▸ hw j)
  exact (Order.lt_succ Λ).not_ge ((mk_ord_toType s).symm.trans_le
    ((mk_le_of_injective hw').trans hx))

/-- Every representation on at most κ coordinates below a common
aleph bound can be encoded by κ ordinal indices and one subset of κ. -/
theorem Represented.jump_code (h : Represented ν κ τ) (hv : ν.IsSingular)
    (ht : κ < ν) (he : ν ≤ ℵ_ α) :
    ∃ (g : Point κ → α.ToType) (S : Set (Point κ)),
      Jump (fun i => ℵ_ (Ordinal.ToType.mk.symm (g i)).val) S τ := by
  classical
  obtain ⟨_,_,hr,I,a,J,hi,_,ha,_,hb,hj,hc,he',hf,_⟩ :=
    (gammaRepresentable_aleph0_iff hv ht).mpr h
  let T := {i | κ < a i}
  obtain ⟨hj',hf'⟩ := restrict_tcf ha hj hr hf (S := T) (he' _ ht)
  have hc' : CompletePossible (fun i : T => a i.val) ℵ₀ τ :=
    ⟨hr,_,hj',complete_restrict hc T,hf'⟩
  have ht' := (mk_set_le T).trans (Order.lt_succ_iff.mp hi)
  obtain ⟨e⟩ := (show Nonempty (T ↪ Point κ) from ht'.trans_eq (mk_ord_toType _).symm)
  have ht₀ : Nonempty T := by
    by_contra h'
    exact hj' ((J.restrictAlong Subtype.val).subset_small
      (J.restrictAlong Subtype.val).empty_small fun i _ => (h' ⟨i⟩).elim)
  let x := Classical.choice ht₀
  have hidx (i : T) : ∃ y : α.ToType, ℵ_ (Ordinal.ToType.mk.symm y).val = a i.val := by
    obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr (ha i.val).aleph0_le
    refine ⟨Ordinal.ToType.mk ⟨β,aleph_lt_aleph.mp (hβ.trans_lt ((hb i.val).trans_le he))⟩,?_⟩
    simp [hβ]
  choose p hp using hidx
  let d : Point κ → T := Function.extend e id (fun _ => x)
  let b (i) := a (d i).val
  have hr' (i) : (b i).IsRegular := ha _
  have hp' (i) : #(Point κ) < b i := (mk_ord_toType _).trans_lt (d i).property
  have hpc : Possible b τ := by
    exact (hc'.map e (by intro i; simp [b,d,e.injective.extend_apply]) hr'
      (fun _ => (mk_subtype_le _).trans_lt (ht'.trans_lt (d _).property))).possible hr'
  refine ⟨p ∘ d,?_⟩
  simp only [Function.comp_apply,hp]
  exact (progressive_jump hr' hp').mp hpc

/-- Any interval filled by representations below the same aleph has
the index bound |α|^κ (or 2^κ when |α| is smaller than 2). The base
of the representation may depend on the target. -/
theorem represented_index_bound (hk : ℵ₀ ≤ κ)
    (h : ∀ ρ, ρ.IsRegular → ℵ_ α < ρ → ρ < θ →
      ∃ ν, ν.IsSingular ∧ κ < ν ∧ ν ≤ ℵ_ α ∧ Represented ν κ ρ) :
    θ < ℵ_ (Order.succ ((max 2 α.card) ^ κ)).ord := by
  let Λ := (max 2 α.card) ^ κ
  have hΛ : ℵ₀ ≤ Λ := hk.trans ((cantor _).le.trans (power_le_power_right (le_max_left _ _)))
  let X := (Point κ → α.ToType) × Set (Point κ)
  have hX : #X ≤ Λ := by
    unfold X
    simp only [mk_prod,mk_arrow,mk_set,lift_id,mk_toType,Point,card_ord]
    exact mul_le_of_le hΛ (power_le_power_right (le_max_right _ _))
      (power_le_power_right (le_max_left _ _))
  have hα : α.card ≤ Λ := (le_max_right _ _).trans (self_le_power _ (one_lt_aleph0.le.trans hk))
  refine regular_interval_index hΛ hα hX
    (fun x ρ => Jump (fun i => ℵ_ (Ordinal.ToType.mk.symm (x.1 i)).val) x.2 ρ)
    (fun _ _ _ h₁ h₂ => h₁.unique h₂) ?_
  intro ρ hr hl hu
  obtain ⟨ν,hv,ht,he,hw⟩ := h _ hr hl hu
  obtain ⟨g,S,hs⟩ := hw.jump_code hv ht he
  exact ⟨⟨g,S⟩,hs⟩

theorem ppAt_index_bound (hm : μ.IsSingular) (he : ℵ_ α = μ)
    (hk : ℵ₀ ≤ κ) (ht : κ < μ) :
    ppAt μ κ < ℵ_ (Order.succ ((max 2 α.card) ^ κ)).ord := by
  apply represented_index_bound hk
  intro ρ hr hρ hu
  rw [← ppGammaStrict_aleph0 hm ht] at hu
  exact ⟨μ,hm,ht,he.ge,(GammaRepresentable.of_lt_pp hr (he.symm.trans_lt hρ) hu).represented⟩

/-- The one-block cofinality and the corresponding cardinal power
both have the strict bound from the exercise after Theorem 5.13. -/
theorem small_interval_index {X : Type u} (hm : (#X).IsSingular) (he : ℵ_ α = #X)
    (hk : ℵ₀ ≤ κ) (ht : κ < #X) (hα : α.card ≤ κ) :
    Order.cof (FixedSets X κ) < ℵ_ (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord ∧
      #X ^ κ < ℵ_ (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord := by
  obtain ⟨_,_,hi,hr,ha,hb,hall⟩ := aleph_interval hm he hk hα
  obtain ⟨ν,hv,hκ,hle,_,hw,_⟩ := fixedSets_cof_representation hk hm ht hr hi ha hb hall
  have hΛ : (max 2 α.card) ^ κ ≤ 2 ^ κ :=
    (power_le_power_right (max_le ((two_le_iff_one_lt.mpr one_lt_aleph0).trans hk) hα)).trans_eq
      (power_self_eq hk)
  have hc : Order.cof (FixedSets X κ) < ℵ_ (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord := by
    refine lt_of_lt_of_le (represented_index_bound (α := α) hk ?_)
      (aleph_le_aleph.mpr (ord_le_ord.mpr (Order.succ_le_succ hΛ)))
    exact fun _ hreg hlt hu => ⟨ν,hv,hκ,hle.trans_eq he.symm,
      hw.no_holes hv hκ hreg (hle.trans_lt (he.symm.trans_lt hlt)) hu.le⟩
  refine ⟨hc,?_⟩
  rw [power_eq_cof_max hk ht]
  exact max_lt hc ((Order.lt_succ _).trans_le (le_aleph_ord _))

/-- Abraham–Magidor, Theorems 5.12 and 5.13. No strong-limit or
continuum hypothesis is required. -/
theorem aleph_omega_index :
    Order.cof (FixedSets (Point (ℵ_ Ordinal.omega0.{u})) ℵ₀) <
      ℵ_ (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀)).ord ∧
    (ℵ_ Ordinal.omega0.{u}) ^ ℵ₀ < ℵ_ (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀)).ord := by
  have h := small_interval_index (X := Point (ℵ_ Ordinal.omega0.{u})) (α := Ordinal.omega0)
    (by simpa only [Point,mk_ord_toType] using isSingular_aleph_omega0.{u})
    (mk_ord_toType _).symm (le_refl ℵ₀) (by simp [Point]) (by simp)
  simpa only [Point,mk_ord_toType] using h

/-- The stronger |α|^(cf α) bound for the power set follows in the
singular strong-limit case just by counting small representations. -/
theorem strong_limit_index (hm : (ℵ_ α).IsSingular) (hl : (ℵ_ α).IsStrongLimit)
    (hα : α.card < ℵ_ α) :
    2 ^ (ℵ_ α) < ℵ_ (Order.succ (α.card ^ α.cof)).ord := by
  have hs := hm.isSuccLimit_of_aleph
  have hc : (ℵ_ α).ord.cof = α.cof := by simp [hs]
  have hn : ℵ₀ ≤ α.card := (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hs)).trans (Ordinal.cof_le_card _)
  have he := (strong_limit_endpoint hm hl (aleph_lt_aleph.mpr (lt_ord.mpr hα))).2
  have hb := ppAt_index_bound hm (rfl : ℵ_ α = ℵ_ α)
    (isRegular_cof (isSuccLimit_ord hm.1)).aleph0_le hm.cof_ord_lt
  rw [← he]
  unfold pseudopower
  rw [max_eq_right ((two_le_iff_one_lt.mpr one_lt_aleph0).trans hn),hc] at hb
  rw [hc]
  exact hb

end InfinitaryCombinatorics.PCF
