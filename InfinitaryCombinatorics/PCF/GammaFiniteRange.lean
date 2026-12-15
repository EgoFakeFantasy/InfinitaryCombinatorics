import InfinitaryCombinatorics.PCF.GammaReduction

/-!
# Finitely many critical bases and pseudopowers

The least-base argument of Gitik–Shelah (Sh:412, Theorem 1.5), and the
uncountable-cofinality case of Eisworth, Theorem 5.3.1. A fixed lower cut
is essential to the monotonicity of least bases. In the pseudopower
application it is constructed simultaneously for any countable sample.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ κ θ σ ρ η ν : Cardinal.{u}}

/-- Bases in (κ,μ] whose restricted pseudopower reaches μ. -/
def gammaCrossings (μ κ θ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {η | κ < η ∧ η ≤ μ ∧ η.IsSingular ∧ σ ≤ η.ord.cof ∧ η.ord.cof < θ ∧
    μ ≤ ppGammaStrict η θ σ}

theorem gammaCrossings_mono (hle : ρ ≤ θ) :
    gammaCrossings μ κ ρ σ ⊆ gammaCrossings μ κ θ σ := by
  rintro η ⟨hκ,hμ,hs,hlo,hhi,hp⟩
  exact ⟨hκ,hμ,hs,hlo,hhi.trans_le hle,hp.trans (ppGammaStrict_mono _ hle le_rfl)⟩

/-- The argument works with all cutoffs at once, including empty
crossing sets; no infinite descending sequence of least bases is needed. -/
theorem finite_least_crossings (μ κ σ θ : Cardinal.{u}) :
    {η | ∃ ρ < θ, IsLeast (gammaCrossings μ κ ρ σ) η}.Finite := by
  induction θ using Cardinal.lt_wf.induction with
  | ind θ ih =>
    let S := {η | ∃ ρ < θ, IsLeast (gammaCrossings μ κ ρ σ) η}
    rcases S.eq_empty_or_nonempty with he | hn
    · change S.Finite
      rw [he]
      exact finite_empty
    obtain ⟨η,⟨ρ,hρ,hη⟩,hmin⟩ := Cardinal.lt_wf.has_min S hn
    apply ((ih ρ hρ).insert η).subset
    rintro ν ⟨χ,hχ,hν⟩
    rcases lt_or_ge χ ρ with hl | hl
    · exact Or.inr ⟨χ,hl,hν⟩
    · exact Or.inl (le_antisymm (hν.2 (gammaCrossings_mono hl hη.1))
        (le_of_not_gt (hmin ν ⟨χ,hχ,hν⟩)))

/-- An earlier failure of closure would already reach μ, by inverse
monotonicity. This is why the lower cut is **open**. -/
theorem closed_of_least_crossing (ht : θ ≤ κ) (hr : θ.IsRegular)
    (h : IsLeast (gammaCrossings μ κ θ σ) η) : GammaClosedBeyond η θ σ κ := by
  obtain ⟨⟨hk,hl,_,_,_,hp⟩,hm⟩ := h
  refine ⟨hk,fun ν hκ hν hn hlo hhi => lt_of_not_ge fun he => ?_⟩
  have hv := ppGammaStrict_inverse_mono hn (ht.trans hκ.le) hr hν he
  exact hν.not_ge (hm ⟨hκ,hν.le.trans hl,hn,hlo,hhi,hp.trans hv⟩)

/-- The least base computes the largest relevant pseudopower and
its value is independent of the particular regular cutoff selecting it. -/
theorem pp_of_least_crossing (ht : θ ≤ κ) (hr : θ.IsRegular) (hs : σ.IsRegular)
    (h : IsLeast (gammaCrossings μ κ θ σ) η) :
    ppGammaStrict η θ σ = ppGammaStrict η (Order.succ η.ord.cof) σ ∧
    ∀ ν, κ < ν → ν ≤ μ → ν.IsSingular → σ ≤ ν.ord.cof → ν.ord.cof < θ →
      ppGammaStrict ν θ σ ≤ ppGammaStrict η θ σ := by
  have hc : EventuallyGammaClosed η θ σ := ⟨κ,closed_of_least_crossing ht hr h⟩
  obtain ⟨⟨hk,hμ,hn,_,hhi,hp⟩,hm⟩ := h
  refine ⟨hc.pp_eq (ht.trans_lt hk) hr hs hhi,?_⟩
  intro ν hκ hν hν' hlo hhi'
  rcases le_or_gt (ppGammaStrict ν θ σ) μ with hl | hl
  · exact hl.trans hp
  rcases (hm ⟨hκ,hν,hν',hlo,hhi',hl.le⟩).eq_or_lt with he | he
  · exact he ▸ le_rfl
  exact ppGammaStrict_inverse_mono hn (ht.trans hk.le) hr he (hν.trans hp)

/-- A singular μ has a terminal representative above every sufficiently
large cut. Its base can be μ itself. -/
theorem pp_tail_minimum (hm : μ.IsSingular) (hθ : θ < μ) (hr : θ.IsRegular)
    (hs : σ.IsRegular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ∃ ξ < μ, ∀ κ, ξ ≤ κ → κ < μ → ∃ η,
      IsLeast (gammaCrossings μ κ θ σ) η ∧
      ppGammaStrict μ θ σ = ppGammaStrict η (Order.succ η.ord.cof) σ := by
  obtain ⟨ξ,hξ,hd⟩ := gamma_eventual_descent hm hθ hr hlo hhi
  refine ⟨max θ ξ,max_lt hθ hξ,fun κ hk hκ => ?_⟩
  have hb := (Order.lt_succ μ).le.trans (ppGammaStrict_lower hm hlo hhi)
  obtain ⟨η,hη,hle⟩ := Cardinal.lt_wf.has_min (gammaCrossings μ κ θ σ)
    ⟨μ,hκ,le_rfl,hm,hlo,hhi,hb⟩
  have hmin : IsLeast (gammaCrossings μ κ θ σ) η :=
    ⟨hη,fun ν hν => le_of_not_gt (hle ν hν)⟩
  obtain ⟨he,hmax⟩ := pp_of_least_crossing ((le_max_left _ _).trans hk) hr hs hmin
  refine ⟨η,hmin,(le_antisymm (hmax μ hκ le_rfl hm hlo hhi) ?_).trans he⟩
  rcases hη.2.1.eq_or_lt with rfl | hl
  · exact le_rfl
  refine csSup_le' fun τ ht => ?_
  rcases le_or_gt τ μ with h | h
  · exact h.trans hb
  exact (hd η (((le_max_right _ _).trans hk).trans_lt hη.1) hl τ h ht).le_pp

/-- The range of restricted pseudopowers, for a singular base of
uncountable cofinality. Neither the cut nor the least base is assumed
to be fixed at the start of the proof. -/
theorem ppGammaStrict_finite (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hs : σ.IsRegular) (hlo : σ ≤ μ.ord.cof) :
    {M | ∃ θ, θ.IsRegular ∧ μ.ord.cof < θ ∧ θ < μ ∧ M = ppGammaStrict μ θ σ}.Finite := by
  classical
  let S := {M | ∃ θ, θ.IsRegular ∧ μ.ord.cof < θ ∧ θ < μ ∧ M = ppGammaStrict μ θ σ}
  change S.Finite
  by_contra hi
  let f := Set.Infinite.natEmbedding S hi
  choose θ hr hlo' ht he using fun i => (f i).property
  choose ξ hξ hd using fun i => pp_tail_minimum hm (ht i) (hr i) hs hlo (hlo' i)
  let c (i : ULift.{u} ℕ) := ξ i.down
  let κ := ⨆ i, c i
  have hk : κ < μ := iSup_lt_of_lt_cof_ord (by simpa using hu) (fun i => hξ i.down)
  have hb (i : ℕ) : ξ i ≤ κ :=
    le_ciSup (f := c) ⟨μ,forall_mem_range.mpr fun j => (hξ j.down).le⟩ (ULift.up i)
  have hsv := (finite_least_crossings μ κ σ μ).image
    (fun η => ppGammaStrict η (Order.succ η.ord.cof) σ)
  have hfin : (range (fun i => (f i).val)).Finite := by
    refine hsv.subset ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨η,hη,h⟩ := hd i κ (hb i) hk
    exact ⟨η,⟨θ i,ht i,hη⟩,((he i).trans h).symm⟩
  exact infinite_range_of_injective (Subtype.val_injective.comp f.injective) hfin

/-- Pick a maximizing cutoff from a finite set of numerical values,
not necessarily a finite set of cutoffs. -/
theorem max_cutoff {D : Cardinal.{u} → Prop} {f : Cardinal.{u} → Cardinal.{u}}
    (hf : {M | ∃ ρ, D ρ ∧ M = f ρ}.Finite) (hd : ∃ ρ, D ρ) :
    ∃ ρ, D ρ ∧ ∀ ν, D ν → f ν ≤ f ρ := by
  obtain ⟨ρ,hρ⟩ := hd
  obtain ⟨M,⟨χ,hχ,rfl⟩,hmax⟩ := Set.Finite.exists_maximalFor id _ hf ⟨_,ρ,hρ,rfl⟩
  exact ⟨χ,hχ,fun ν hν => le_of_not_gt fun h =>
    h.not_ge (hmax (j := f ν) ⟨ν,hν,rfl⟩ h.le)⟩

/-- No limit jump: each cutoff, regular or singular, already takes a
value seen at some regular cutoff no greater than it. -/
theorem ppGammaStrict_attained_cutoff (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hs : σ.IsRegular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) (ht : θ < μ) :
    ∃ ρ, ρ.IsRegular ∧ μ.ord.cof < ρ ∧ ρ ≤ θ ∧
      ppGammaStrict μ θ σ = ppGammaStrict μ ρ σ := by
  have hf : {M | ∃ ρ, (ρ.IsRegular ∧ μ.ord.cof < ρ ∧ ρ ≤ θ) ∧
      M = ppGammaStrict μ ρ σ}.Finite := by
    apply (ppGammaStrict_finite hm hu hs hlo).subset
    rintro _ ⟨ρ,⟨hr,hhi',hρ⟩,rfl⟩
    exact ⟨ρ,hr,hhi',hρ.trans_lt ht,rfl⟩
  obtain ⟨ρ,⟨hr,hhi',hρ⟩,hmax⟩ := max_cutoff hf
    ⟨_,isRegular_succ hu.le,Order.lt_succ _,Order.succ_le_iff.mpr hhi⟩
  refine ⟨ρ,hr,hhi',hρ,le_antisymm (csSup_le' ?_) (ppGammaStrict_mono _ hρ le_rfl)⟩
  intro τ hτ
  obtain ⟨ν,hν,h⟩ := GammaRepresentable.to_gammaRep hτ
  have hl := h.cof_bounds.2
  exact (h.representable hm (Order.lt_succ _) (hν.trans ht)).le_pp.trans
    (hmax _ ⟨isRegular_succ (hu.le.trans hl),hl.trans_lt (Order.lt_succ _),
      Order.succ_le_iff.mpr hν⟩)

/-- Finite range with *all* cutoffs in (cf μ,μ). -/
theorem ppGammaStrict_finite_all (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    (hs : σ.IsRegular) (hlo : σ ≤ μ.ord.cof) :
    {M | ∃ θ, μ.ord.cof < θ ∧ θ < μ ∧ M = ppGammaStrict μ θ σ}.Finite := by
  apply (ppGammaStrict_finite hm hu hs hlo).subset
  rintro _ ⟨θ,hhi,ht,rfl⟩
  obtain ⟨ρ,hr,hi,hρ,he⟩ := ppGammaStrict_attained_cutoff hm hu hs hlo hhi ht
  exact ⟨ρ,hr,hi,hρ.trans_lt ht,he⟩

end InfinitaryCombinatorics.PCF
