import InfinitaryCombinatorics.PCF.HeightLimit
import InfinitaryCombinatorics.PCF.BoundedRowLabels

/-!
# Countably supported captures force a whole gap of large pp

The witnessing singulars below χ arise from actual countable
subsets of the *original* increasing labels, one above every
prescribed bound. No interval theorem for pcf is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {θ τ χ : Cardinal.{u}}
  {U : Ideal I} {P : (I → ℕ) → Prop} {r : I → ℕ → A}
  {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}

/-- Countable width and the actual escape cofinality give ordinary
pp, not just a representation in a larger width. -/
theorem RisingSpectrum.countable_cuts (h : RisingSpectrum a r U P ℵ₀ θ τ f b)
    (hc : ℵ₀ < χ.ord.cof) (hs : Factors b χ)
    {S : Set (Point θ)} (hS : IsCofinal S) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
      FactorLimit (fun y : S => b y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  obtain ⟨x,hx⟩ := hs.tend _ hξ
  have ht : IsCofinal (S ∩ Ici x) := by
    intro i
    obtain ⟨j,hj,h⟩ := hS (max x i)
    exact ⟨j,⟨hj,(le_max_left x i).trans h⟩,(le_max_right x i).trans h⟩
  obtain ⟨Y,hy,hY,ho⟩ := h.captures _ ht
  let d (i : Y) := b i.val
  have hr (i) : (d i).IsRegular := h.regular _
  have hp (i) : #Y < d i := hY.trans_lt (h.wide _)
  have hd : Possible d τ := (possible_restrict_iff h.regular Y).mpr ho
  rcases ((completePossible_aleph0_iff hr).mpr hd).coordinate_or_limit hr hp with
      ⟨i,hi⟩ | ⟨ν,hl,hg⟩
  · exact ((h.lower i.val).ne hi).elim
  obtain ⟨i,_,hi⟩ := hl.2 _ hl.1
  have hv : ν < χ := by
    have hm : (⨆ i, d i) < χ := iSup_lt_of_lt_cof_ord (hY.trans_lt hc)
      (fun i => hs.below i.val)
    by_contra! hh
    obtain ⟨j,hj,_⟩ := hl.2 _ (hm.trans_le hh)
    exact hj.not_ge (le_ciSup Cardinal.bddAbove_of_small j)
  have hn := hl.singular hr hp
  have he : ν.ord.cof = ℵ₀ := le_antisymm (hl.cof_le.trans hY)
    (isRegular_cof (isSuccLimit_ord hn.aleph0_le)).aleph0_le
  have hw := (hg.mono (Order.succ_le_succ hY) le_rfl).represented
  refine ⟨ν,(hx i.val (hy i.property).2).trans hi,hv,hn,he,⟨hl.1,?_⟩,hw,?_⟩
  · intro ζ hζ
    obtain ⟨j,hj,hj'⟩ := hl.2 _ hζ
    exact ⟨⟨j.val,(hy j.property).1⟩,hj,hj'⟩
  rw [pseudopower,he]
  exact le_csSup (s := {ρ | Represented ν ℵ₀ ρ})
    ⟨ν ^ ℵ₀,fun _ hl' => (Represented.bounds hl').2⟩ hw

/-- No new labels near this cut can be explained just by reading
a different positive finite row or the terminal row at a later
point of the original continuous presentation. -/
theorem heightCut_last_gap {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
    (hδ : δ = Order.succ ℵ₀) (hm : χ < μ) (hc : ℵ₀ < χ.ord.cof)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    ∃ ξ < χ, ∀ ν, ξ < ν → ν < χ → ∀ n, ν ∉ range (horizontalRow k n) := by
  obtain ⟨t,ht⟩ := he χ hm
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  let S := {p : Point δ × ℕ | rowArray k p < χ}
  have hS : S.Countable := by
    apply (htc.prod (countable_univ : (univ : Set ℕ).Countable)).mono
    rintro ⟨i,n⟩ hi
    exact ⟨hg.lt_iff_lt.mp ((base_lt_horizontalRow k n i).trans
      ((show horizontalRow k n i < χ from hi).trans ht)),mem_univ n⟩
  let z (p : S) := rowArray k p.val
  refine ⟨⨆ p, z p,iSup_lt_of_lt_cof_ord
    ((le_aleph0_iff_set_countable.mpr hS).trans_lt hc) (fun p => p.property),?_⟩
  rintro ν hlo hhi n ⟨i,rfl⟩
  exact hlo.not_ge (le_ciSup (Cardinal.bddAbove_of_small (s := range z)) ⟨(i,n),hhi⟩)

end InfinitaryCombinatorics.PCF
