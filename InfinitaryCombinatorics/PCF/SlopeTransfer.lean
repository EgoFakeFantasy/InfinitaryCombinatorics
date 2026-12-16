import InfinitaryCombinatorics.PCF.GapSlopes

/-!
# Sh:805, Theorem 2.7: stationary transfer to two full wedge products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

/-- The same ladder, with all station coordinates retained, works in both
orientations. The frontier or scale-cut alternatives have not been excluded. -/
theorem FiniteRowClub.stationary_slope_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          GapMeshTransfer k i t a e (c 0) ∧ (∀ m, (k (e m)).IsSingular) ∧
          (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          (SlopeBlock k t a c → SlopeAlternative k i t e a (c 0)) ∧
          (c 0 = horizontalRow k 0 t ∨ GapAnchor k t a c → SlopeAlternative k i t e a (c 0)) ∧
          (c 0 = horizontalRow k 0 t → k t ≤ omegaSquareStep (k i) →
            SeparatedSlopes k e a (c 0) (c 0))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,hmsh,hs,hr⟩
  exact ⟨hi,hi',hik,hcf,t,e,c,hl,p,hmsh,hs,hr,p.slopes h,
    fun h0 => p.slopes h (p.block_of_endpoint h hl h0),fun h0 => p.endpoint_slopes h h0 hl⟩

end InfinitaryCombinatorics.PCF
