import InfinitaryCombinatorics.PCF.FirstGapLadder

/-!
# Stationary gap ladders on any prescribed stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The same cut has countable cofinality and the ordinary-width
representations for the terminal and every late row. -/
theorem FiniteRowClub.stationary_first_gap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,hs⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad
    (stationary_inter_isClub hcf hS H.ambient)
  have hob (j) : omegaStep (k j) < μ := by
    obtain ⟨l,hjl⟩ := exists_gt j
    obtain ⟨x,hx,hlx⟩ := H.club.isCofinal l
    exact (omegaStep_le (hg (hjl.trans_le hlx))
      (hc.singular hg (H.limits _ hx) hu (hk x))).trans_lt (hb x)
  refine ⟨a,PcfProject.stationary_mono ?_ hs⟩
  rintro i ⟨hi,hcf',hsi,hcof,e,c,p⟩
  obtain ⟨l,hl⟩ := he _ (hob i)
  let Z := {j | omegaStep (k i) ≤ k j}
  obtain ⟨t,ht,hmin⟩ := wellFounded_lt.has_min Z ⟨l,hl.le⟩
  exact ⟨strictLimitPoints_mono inter_subset_left hi,hcf',hsi,hcof,t,e,c,
    hm.isSuccLimit.succ_lt (hob t),p.first_gap h inter_subset_right inter_subset_left
      ⟨ht,fun x hx => le_of_not_gt (hmin x hx)⟩⟩

end InfinitaryCombinatorics.PCF
