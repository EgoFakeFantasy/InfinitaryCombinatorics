import InfinitaryCombinatorics.PCF.RowCutWidth
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Row transfer across gaps in the prescribed sequence

The failure test from Sh:805, Theorem 2.7, can be strengthened
by looking at the next *actual* entry of the sequence beyond the
first ω-block. It need not be that block's endpoint. This gives
another conditional transfer, not the general theorem.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Failure requires the whole ω block above the first admissible
later coordinate to fit below the inclusive pseudopower, simultaneously
with ordinary two-block excess at the same stationary set of cuts. -/
theorem FiniteRowClub.stationary_gap_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hn : ¬ OmegaOneClub k μ) :
    ∃ S : Set (Point δ), PcfProject.Stationary S ∧
      ∀ i ∈ S, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
        omegaStep (omegaStep (k i)) ≤ pseudopower (k i) ∧
        ∃ t, i < t ∧ IsLeast {j | omegaStep (k i) ≤ k j} t ∧
          omegaStep (k t) ≤ ppAt (k i) #(Iio i) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨C,_,_,hrow,R,_,N,S,_,hS,hs⟩ :=
    hf.stationary_windows_of_failure hm hd hu hk hb hg hc he hw IsClub.univ hn
  refine ⟨S,hS,fun i hi => ?_⟩
  obtain ⟨hl,hsi,hpp,_,hwindows⟩ := hs i hi
  obtain ⟨j,hj⟩ := exists_gt i
  obtain ⟨x,hx,hjx⟩ := stationary_isCofinal hS j
  have hx' := omegaStep_le (hg (hj.trans_le hjx)) (hs x hx).2.1
  let T := {t | omegaStep (k i) ≤ k t}
  obtain ⟨t,ht,hmin⟩ := wellFounded_lt.has_min T ⟨x,hx'⟩
  have hm' : IsLeast T t := ⟨ht,fun u hu => le_of_not_gt (hmin u hu)⟩
  have hgap (u) (hu : omegaStep (k i) ≤ k u) : k t ≤ k u := hg.monotone (hm'.2 hu)
  refine ⟨hl,hsi,hpp,t,hg.lt_iff_lt.mp ((lt_omegaStep _).trans_le ht),hm',?_⟩
  apply le_of_not_gt
  intro hlow
  obtain ⟨r,hr⟩ := below_omegaStep hlow
  obtain ⟨m,hmr,hjump⟩ := hwindows (max N r) (le_max_left _ _)
  have hle := hjump.lower_across_gap hm (fun j => (hu.trans (hk j)).le) hg hc hl hsi
    (mk_le_mk_of_subset (show C ∩ Iio i ⊆ Iio i from inter_subset_right))
    ((initial_small i).trans (hk i)) (hb t) hgap (hrow m)
  have hstep := (le_max_right N r).trans hmr.1
  exact hr.not_ge (((finStep_strictMono _).monotone (Nat.succ_le_succ hstep)).trans hle)

/-- In the separated case no premature finite-row loss is possible.
The hypothesis may be imposed on a club only and has no constraint
when the ordinary jump is already short. -/
theorem FiniteRowClub.omega_of_gap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hgap : ∀ i ∈ D, Order.IsSuccLimit i →
      omegaStep (omegaStep (k i)) ≤ pseudopower (k i) →
      ∀ t, i < t → IsLeast {j | omegaStep (k i) ≤ k j} t →
        ppAt (k i) #(Iio i) < omegaStep (k t)) :
    OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨S,hS,h⟩ := hf.stationary_gap_of_failure hm hd hu hk hb hg hc he hw hn
  obtain ⟨i,hi,hit⟩ := stationary_meets_club hS hD
  obtain ⟨hl,_,hpp,t,ht,hm',hb'⟩ := h i hi
  exact hb'.not_gt (hgap i hit hl hpp t ht hm')

/-- At ω₁ the gap hypothesis uses ordinary pp. There is no need
to widen the products at countable limit cuts. -/
theorem FiniteRowClub.omega_of_alephOne_gap {μ : Cardinal.{u}} {k : Point (Order.succ ℵ₀) → Cardinal.{u}}
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular)
    (hk : ∀ i, Order.succ ℵ₀ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point (Order.succ ℵ₀))} (hD : IsClub D)
    (hgap : ∀ i ∈ D, Order.IsSuccLimit i →
      ∀ t, omegaStep (k i) ≤ k t → pseudopower (k i) < omegaStep (k t)) :
    OmegaOneClub k μ := by
  apply hf.omega_of_gap hm (isRegular_succ le_rfl) (Order.lt_succ _) hk hb hg hc he hw hD
  intro i hi hl _ t _ ht
  have hs := hc.singular hg hl (Order.lt_succ _) (hk i)
  have hsmall := Order.lt_succ_iff.mp (initial_small i)
  have hcf := (hc.cof_le_at hg hl hs.pos).trans (Order.cof_le_cardinalMk _)
  have heq := le_antisymm hcf
    (hsmall.trans (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le)
  rw [← heq]
  exact hgap i hi hl t ht.1

end InfinitaryCombinatorics.PCF
