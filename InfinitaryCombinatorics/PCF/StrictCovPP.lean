import InfinitaryCombinatorics.PCF.CovPP
import InfinitaryCombinatorics.PCF.GammaDichotomy

/-!
# Strict covering parameters at singular cardinals

Shelah, *Cardinal Arithmetic*, II.5.4; Eisworth, *The Pseudopower
Dichotomy*, Theorem 1.5.1. The block bound really is < μ here, not
≤ κ for some fixed κ < μ. In fact the value stabilizes below μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ θ σ κ ρ τ M : Cardinal.{u}}

/-- A witness to cov(|X|, κ, θ, σ) ≤ M, with all three cutoffs strict. -/
def StrictCoverBound (X : Type u) (κ θ σ M : Cardinal.{u}) :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C < κ) ∧
    ∀ S : Set X, #S < θ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ S ⊆ ⋃₀ F

noncomputable def strictCov (X : Type u) (κ θ σ : Cardinal.{u}) :=
  sInf {M | StrictCoverBound X κ θ σ M}

theorem strictCov_spec (ht : θ ≤ κ) (hs : 1 < σ) :
    IsLeast {M | StrictCoverBound X κ θ σ M} (strictCov X κ θ σ) := by
  let P := {C : Set X | #C < κ}
  have h : StrictCoverBound X κ θ σ #P := by
    refine ⟨P,le_rfl,fun _ h => h,fun S hS => ⟨{S},singleton_subset_iff.mpr
      (hS.trans_le ht),by simpa using hs,by simp⟩⟩
  obtain ⟨M,hM,hm⟩ := Cardinal.lt_wf.has_min {M | StrictCoverBound X κ θ σ M} ⟨_,h⟩
  have he : IsLeast {M | StrictCoverBound X κ θ σ M} M :=
    ⟨hM,fun _ h' => le_of_not_gt (hm _ h')⟩
  exact (show strictCov X κ θ σ = M from he.csInf_eq).symm ▸ he

theorem strictCoverBound_succ_iff :
    StrictCoverBound X (Order.succ κ) (Order.succ θ) σ M ↔ CoverBound X κ θ σ M := by
  simp only [StrictCoverBound,CoverBound,Order.lt_succ_iff]

theorem strictCov_succ :
    strictCov X (Order.succ κ) (Order.succ θ) σ = covSize X κ θ σ := by
  simp only [strictCov,covSize,strictCoverBound_succ_iff]

/-- A single bound on all represented targets, even if the blocks have
sizes unbounded in μ. -/
theorem StrictCoverBound.pp_le (h : StrictCoverBound X κ θ σ M)
    (hv : κ ≤ μ) (hl : μ ≤ #X) : ppGammaStrict μ θ σ ≤ M := by
  obtain ⟨P,hp,hs,hcov⟩ := h
  refine csSup_le' fun τ ht => ?_
  obtain ⟨ρ,hρ,hr⟩ := GammaRepresentable.to_gammaRep ht
  by_contra! hn
  obtain ⟨S,hS,he⟩ := hr.escape hl (hp.trans_lt hn) (fun C hc => (hs C hc).trans_le hv)
  obtain ⟨F,hF,hf,h'⟩ := hcov S (hS.trans_lt hρ)
  exact he F hF hf h'

theorem pp_le_strictCov (hX : #X = μ) (ht : θ ≤ μ) (hs : 1 < σ) :
    ppGammaStrict μ θ σ ≤ strictCov X μ θ σ :=
  StrictCoverBound.pp_le (strictCov_spec ht hs).1 le_rfl hX.ge

/-- The inclusive covering construction can be used at a strict target
cutoff by taking the union of one cover per smaller cardinal. -/
theorem strictCoverBound_of_smaller (hin : ℵ₀ ≤ M) (hle : θ ≤ M)
    (h : ∀ ρ < θ, CoverBound X κ ρ σ M) :
    StrictCoverBound X (Order.succ κ) θ σ M := by
  let f (i : Point θ) := (Ordinal.ToType.mk.symm i).val.card
  have hf (i) : f i < θ := lt_ord.mp (Ordinal.ToType.mk.symm i).property
  choose P hp hs hc using fun i => h _ (hf i)
  refine ⟨⋃ i, P i,union_size hin ((mk_ord_toType θ).trans_le hle) hp,?_,?_⟩
  · intro C hC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hC
    exact Order.lt_succ_iff.mpr (hs i C hi)
  · intro T hT
    let i : Point θ := Ordinal.ToType.mk ⟨(#T).ord,ord_lt_ord.mpr hT⟩
    obtain ⟨F,hf,hk,hsub⟩ := hc i T (by simp [f,i])
    exact ⟨F,hf.trans (subset_iUnion _ i),hk,hsub⟩

/-- The same threshold ξ works simultaneously at every smaller size
and every larger block bound. The descent theorem is used only for
targets strictly above μ; it does not require eventual Γ-closure. -/
theorem exists_strictCoverBound (hX : #X = μ) (hm : μ.IsSingular)
    (ht : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ∃ ξ < μ, θ ≤ ξ ∧ ∀ κ, ξ ≤ κ → κ < μ →
      StrictCoverBound X (Order.succ κ) θ σ (ppGammaStrict μ θ σ) := by
  obtain ⟨ξ,hξ,hd⟩ := gamma_eventual_descent hm ht hr hlo hhi
  have hpp := (Order.lt_succ μ).le.trans (ppGammaStrict_lower hm hlo hhi)
  refine ⟨max θ ξ,max_lt ht hξ,le_max_left _ _,?_⟩
  intro κ hk hκ
  obtain ⟨htk,hxk⟩ := max_le_iff.mp hk
  apply strictCoverBound_of_smaller (hm.aleph0_le.trans hpp) (ht.le.trans hpp)
  intro ρ hρ
  apply cover_of_gamma (hr.aleph0_le.trans htk) (hρ.le.trans htk) (hκ.trans_eq hX.symm)
    hs hu (hX.trans_le hpp)
  intro ν hν hν' τ ht'
  rcases le_or_gt τ μ with htle | hτ
  · exact htle.trans hpp
  have hρν := hρ.trans (htk.trans_lt hν)
  have hsing : ν.IsSingular :=
    ⟨hr.aleph0_le.trans (htk.trans hν.le),(ht'.cof_bounds.2.trans_lt hρν).ne⟩
  have hg := ht'.representable hsing hρ hρν
  rcases (hν'.trans_eq hX).eq_or_lt with rfl | hl
  · exact hg.le_pp
  exact (hd ν (hxk.trans_lt hν) hl τ hτ hg).le_pp

/-- For all sufficiently large κ < μ one fixed bound κ on the block
sizes suffices. -/
theorem strictCov_stabilizes (hX : #X = μ) (hm : μ.IsSingular)
    (ht : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ∃ ξ < μ, θ ≤ ξ ∧ ∀ κ, ξ ≤ κ → κ < μ →
      strictCov X (Order.succ κ) θ σ = ppGammaStrict μ θ σ := by
  obtain ⟨ξ,hξ,hθ,he⟩ := exists_strictCoverBound hX hm ht hr hs hu hlo hhi
  refine ⟨ξ,hξ,hθ,fun κ hk hκ => ?_⟩
  have h := strictCov_spec (X := X) ((hθ.trans hk).trans (Order.le_succ κ))
    (one_lt_aleph0.trans hu)
  exact le_antisymm (h.2 (he κ hk hκ))
    (StrictCoverBound.pp_le h.1 (Order.succ_le_iff.mpr hκ) hX.ge)

/-- The strict cov versus pp theorem for uncountable σ. -/
theorem strictCov_eq_pp (hX : #X = μ) (hm : μ.IsSingular)
    (ht : θ < μ) (hr : θ.IsRegular) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    strictCov X μ θ σ = ppGammaStrict μ θ σ := by
  have h1 := one_lt_aleph0.trans hu
  obtain ⟨ξ,hξ,_,he⟩ := exists_strictCoverBound hX hm ht hr hs hu hlo hhi
  obtain ⟨P,hp,hb,hc⟩ := he ξ le_rfl hξ
  exact le_antisymm ((strictCov_spec ht.le h1).2
    ⟨P,hp,fun C hC => (Order.lt_succ_iff.mp (hb C hC)).trans_lt hξ,hc⟩)
    (pp_le_strictCov hX ht.le h1)

end InfinitaryCombinatorics.PCF
