import Mathlib.Order.Interval.Finset.Nat
import InfinitaryCombinatorics.PCF.GammaFiniteRange
import InfinitaryCombinatorics.PCF.StrictCoverSpectrum

/-!
# The Gitik–Shelah finite range theorem

Sh:412, *More on simple forcing notions and forcings with ideals*,
Theorem 1.5 (p. 223). Separate the lower endpoint κ from the open
interval (κ,|X|]. The upper base |X| need not be singular; the tests
range over arbitrary cardinals below κ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {κ μ θ σ : Cardinal.{u}}

/-- At a regular test cutoff either the base term suffices, κ itself
computes the value, or the least crossing *strictly above* κ computes
it with the canonical cutoff. -/
theorem strictCov_range_cases (ht : θ < κ) (hr : θ.IsRegular)
    (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    strictCov X κ θ σ = #X ∨
    (κ.IsSingular ∧ σ ≤ κ.ord.cof ∧ κ.ord.cof < θ ∧
      strictCov X κ θ σ = ppGammaStrict κ θ σ) ∨
    ∃ η, IsLeast (gammaCrossings #X κ θ σ) η ∧
      strictCov X κ θ σ = ppGammaStrict η (Order.succ η.ord.cof) σ := by
  have he := fun {M} => strictCov_le_iff_interval (M := M) ht (hr.aleph0_le.trans ht.le)
    (one_lt_aleph0.trans_le hr.aleph0_le) hl hs hu
  obtain ⟨hX,hb⟩ := he.mp le_rfl
  have hx : ∃ M, (#X = M ∨ ∃ η, IsLeast (gammaCrossings #X κ θ σ) η ∧
      M = ppGammaStrict η (Order.succ η.ord.cof) σ) ∧
      #X ≤ M ∧ M ≤ strictCov X κ θ σ ∧
      ∀ ν, κ < ν → ν ≤ #X → ν.IsSingular → σ ≤ ν.ord.cof → ν.ord.cof < θ →
        ppGammaStrict ν θ σ ≤ M := by
    rcases (gammaCrossings #X κ θ σ).eq_empty_or_nonempty with hem | hn
    · refine ⟨#X,Or.inl rfl,le_rfl,hX,fun ν hk hν hsing hlo hhi => le_of_not_gt fun h => ?_⟩
      have hz : ν ∈ gammaCrossings #X κ θ σ := ⟨hk,hν,hsing,hlo,hhi,h.le⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hem ν) hz
    · obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min _ hn
      have h : IsLeast (gammaCrossings #X κ θ σ) η :=
        ⟨hη,fun ν hν => le_of_not_gt (hmin ν hν)⟩
      obtain ⟨hp,hmax⟩ := pp_of_least_crossing ht.le hr hs h
      obtain ⟨hk,hle,hg,hlo,hhi,hXη⟩ := hη
      exact ⟨_,Or.inr ⟨η,h,hp⟩,hXη,hb η hk.le hle hg hlo hhi,hmax⟩
  obtain ⟨M,hM,hxm,hmc,hm⟩ := hx
  rcases hmc.eq_or_lt with rfl | hm'
  · rcases hM with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hn := mt he.mpr hm'.not_ge
  push Not at hn
  obtain ⟨ν,hκ,hν,hg,hlo,hhi,h⟩ := hn hxm
  rcases hκ.eq_or_lt with heq | hk
  · subst ν
    refine Or.inr (Or.inl ⟨hg,hlo,hhi,le_antisymm (he.mpr
      ⟨hxm.trans h.le,?_⟩) (hb κ le_rfl hν hg hlo hhi)⟩)
    intro ν hκ hν' hν'' hlo' hhi'
    rcases hκ.eq_or_lt with rfl | hk
    · exact le_rfl
    exact (hm ν hk hν' hν'' hlo' hhi').trans h.le
  exact (h.not_ge (hm ν hk hν hg hlo hhi)).elim

/-- Finiteness for regular tests, for arbitrary κ below |X|. -/
theorem strictCov_finite_regular (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    {M | ∃ θ, θ.IsRegular ∧ θ < κ ∧ M = strictCov X κ θ σ}.Finite := by
  let E := {M | ∃ θ, θ.IsRegular ∧ θ < κ ∧ κ.IsSingular ∧
    σ ≤ κ.ord.cof ∧ κ.ord.cof < θ ∧ M = ppGammaStrict κ θ σ}
  have hE : E.Finite := by
    rcases E.eq_empty_or_nonempty with hem | ⟨_,_,_,_,hk,hlo,_⟩
    · rw [hem]
      exact finite_empty
    · apply (ppGammaStrict_finite hk (hu.trans_le hlo) hs hlo).subset
      rintro _ ⟨θ,hr,ht,_,_,hi,rfl⟩
      exact ⟨θ,hr,hi,ht,rfl⟩
  have hI := (finite_least_crossings #X κ σ κ).image
    (fun η => ppGammaStrict η (Order.succ η.ord.cof) σ)
  apply ((hE.union hI).insert #X).subset
  rintro _ ⟨θ,hr,ht,rfl⟩
  rcases strictCov_range_cases ht hr hl hs hu with h | ⟨hg,hlo,hhi,h⟩ | ⟨η,hη,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨θ,hr,ht,hg,hlo,hhi,h⟩)
  · exact Or.inr (Or.inr ⟨η,⟨θ,ht,hη⟩,h.symm⟩)

/-- A test parameter above ℵ₀ has the same value as a regular
parameter at most that large. -/
theorem strictCov_attained_cutoff (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hθ : ℵ₀ < θ) (ht : θ < κ) :
    ∃ ρ, ρ.IsRegular ∧ ρ ≤ θ ∧ strictCov X κ θ σ = strictCov X κ ρ σ := by
  have hf : {M | ∃ ρ, (ρ.IsRegular ∧ ρ ≤ θ) ∧ M = strictCov X κ ρ σ}.Finite := by
    apply (strictCov_finite_regular hl hs hu).subset
    rintro _ ⟨ρ,⟨hr,hρ⟩,rfl⟩
    exact ⟨ρ,hr,hρ.trans_lt ht,rfl⟩
  obtain ⟨ρ,⟨hr,hρ⟩,hmax⟩ := max_cutoff hf ⟨_,isRegular_aleph0,hθ.le⟩
  have hk := hθ.le.trans ht.le
  have h1 := one_lt_aleph0.trans hu
  have hb := ((strictCov_le_iff_interval (hρ.trans_lt ht) hk
    (one_lt_aleph0.trans_le hr.aleph0_le) hl hs hu).mp le_rfl).1
  exact ⟨ρ,hr,hρ,le_antisymm (strictCov_le_of_regular ht.le h1
    (hk.trans (hl.le.trans hb)) (ht.le.trans (hl.le.trans hb)) hθ
    (fun ν hν hle => hmax ν ⟨hν,hle⟩)) (strictCov_mono hρ ht.le h1)⟩

/-- Sh:412, Theorem 1.5, for any uncountable regular covering
multiplicity. No regularity, cofinality or infinitude condition on κ. -/
theorem strictCov_finite (hl : κ < #X) (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    {M | ∃ θ < κ, M = strictCov X κ θ σ}.Finite := by
  rcases lt_or_ge κ ℵ₀ with hk | hk
  · obtain ⟨n,rfl⟩ := lt_aleph0.mp hk
    apply ((Set.finite_Iio n).image (fun m : ℕ => strictCov X n m σ)).subset
    rintro _ ⟨θ,hθ,rfl⟩
    obtain ⟨m,rfl⟩ := lt_aleph0.mp (hθ.trans hk)
    exact ⟨m,Nat.cast_lt.mp hθ,rfl⟩
  have hf := strictCov_finite_regular hl hs hu
  apply (((hf.insert #X).insert (strictCov X κ 0 σ)).insert (strictCov X κ 1 σ)).subset
  rintro _ ⟨θ,ht,rfl⟩
  rcases le_or_gt θ 1 with h | h
  · rcases Cardinal.le_one_iff.mp h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  right
  right
  rcases le_or_gt θ ℵ₀ with hθ | hθ
  · left
    exact le_antisymm ((strictCov_le_iff_interval ht hk h hl hs hu).mpr
      ⟨le_rfl,fun _ _ _ _ hlo hhi =>
        False.elim ((hθ.trans (hu.le.trans hlo)).not_gt hhi)⟩)
      ((strictCov_le_iff_interval ht hk h hl hs hu).mp le_rfl).1
  · obtain ⟨ρ,hr,hρ,he⟩ := strictCov_attained_cutoff hl hs hu hθ ht
    exact Or.inr ⟨ρ,hr,hρ.trans_lt ht,he⟩

/-- Gitik–Shelah's original ℵ₁ case, stated for cardinals. -/
theorem gitik_shelah_cover_finite (hl : κ < μ) :
    {M | ∃ θ < κ, M = strictCov (Point μ) κ θ (ℵ_ 1)}.Finite :=
  strictCov_finite (hl.trans_eq (mk_ord_toType μ).symm) isRegular_aleph_one aleph0_lt_aleph_one

end InfinitaryCombinatorics.PCF
