import InfinitaryCombinatorics.PCF.PrescribedPpSegments
import InfinitaryCombinatorics.PCF.RowGapThreshold

/-!
# Where a finite-row obstruction must live

An alternative in the setting of Sh:805, Theorem 2.7. At successor
length θ⁺ a uniformly small inclusive pseudopower spectrum prevents
all unbounded jumps across the next closed endpoint. It does not rule
out a label at an omitted index INSIDE such an interval.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ θ : Cardinal.{u}} {k : Point (Order.succ θ) → Cardinal.{u}}

/-- The second alternative keeps both the exact row labels and the
original trace. The width is θ, which may be singular. -/
theorem FiniteRowClub.high_or_internal (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hθ : ℵ₀ ≤ θ) (hk : ∀ i, Order.succ θ < k i)
    (hb : ∀ i, k i < μ) (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hn : ¬ OmegaOneClub k μ) :
    (∃ D : Set (Point (Order.succ θ)), IsClub D ∧ ∀ i ∈ D,
      Order.IsSuccLimit i ∧ (k i).IsSingular ∧ μ ≤ ppAt (k i) θ) ∨
    ∀ D : Set (Point (Order.succ θ)), IsClub D →
      ∃ C ⊆ D, IsClub C ∧
        (∀ i ∈ C, ∀ j ∈ C, i < j → ppAt (k i) θ < k j) ∧
        ∃ R : ℕ → ℕ, (∀ n, n ≤ R n) ∧ ∃ N : ℕ,
          ∃ S ⊆ C, PcfProject.Stationary S ∧ ∀ i ∈ S, Order.IsSuccLimit i ∧
            (k i).IsSingular ∧ omegaStep (omegaStep (k i)) ≤ pseudopower (k i) ∧
            OmegaPrefixExcess k C i ∧
            ∀ n ≥ N, ∃ m ∈ Icc n (R n), ∃ t,
              i < t ∧ t ∉ C ∧ (∀ j ∈ C, i < j → t < j) ∧ omegaStep (k i) ≤ k t ∧
              finStep (k t) (m+1) ≤ ppAt (k i) θ ∧
              RowCutTcf k C i m (finStep (k t) (m+1)) := by
  classical
  have hd := isRegular_succ hθ
  have hu := hθ.trans_lt (Order.lt_succ θ)
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have ht : Order.succ θ < μ := (hk (Classical.arbitrary _)).trans (hb _)
  have hco (i) (hl : Order.IsSuccLimit i) : (k i).ord.cof ≤ θ :=
    (hc.cof_eq_at hg hl).le.trans
      ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small i)))
  by_cases hcl : EventuallyGammaClosed μ (Order.succ θ) ℵ₀
  · right
    intro D hD
    obtain ⟨ξ,_,_,E,hE,hcut⟩ :=
      (eventuallyGammaClosed_iff_prescribed_club hm hd hu hd ht hg hc hb he).mp hcl
    have hne : Order.cof (Point (Order.succ θ)) ≠ ℵ₀ :=
      ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
    obtain ⟨C,hsub,hC,hrow,R,hR,N,S,hSC,hS,hs⟩ :=
      hf.stationary_windows_of_failure hm hd hu hk hb hg hc he hw (hD.inter hne hE) hn
    have hbnd (i) (hi : i ∈ C) (j) (hj : j ∈ C) (hij : i < j) : ppAt (k i) θ < k j := by
      obtain ⟨hl,hsi,hi'⟩ := hcut i (hsub hi).2
      have hj' := (hcut j (hsub hj).2).2.2
      rw [← ppGammaStrict_aleph0 hsi ((Order.lt_succ _).trans (hk i))]
      exact hj'.2 _ hi'.1 (hg hij) hsi
        (isRegular_cof (isSuccLimit_ord hsi.aleph0_le)).aleph0_le
        (Order.lt_succ_iff.mpr (hco i hl))
    refine ⟨C,fun _ hi => (hsub hi).1,hC,hbnd,R,hR,N,S,hSC,hS,fun i hi => ?_⟩
    obtain ⟨hl,hsi,hpp,hx,hwin⟩ := hs i hi
    refine ⟨hl,hsi,hpp,hx,fun n hN => ?_⟩
    obtain ⟨m,hmR,hjump⟩ := hwin n hN
    obtain ⟨ν,hν,hg'⟩ := hjump.gap hm (hrow m)
    have hr := hν.representable (fun j => (hu.trans (hk j)).le) hg hc hl hsi
      ((mk_le_mk_of_subset (show C ∩ Iio i ⊆ Iio i from inter_subset_right)).trans
        (Order.lt_succ_iff.mp (initial_small i))) ((Order.lt_succ θ).trans (hk i))
    have hle := hr.le_pp.trans_eq (ppGammaStrict_aleph0 hsi ((Order.lt_succ θ).trans (hk i)))
    have hall (j) (hj : j ∈ C) (hij : i < j) := hle.trans_lt (hbnd i (hSC hi) j hj hij)
    rcases hg' with hbig | ⟨t,ht',rfl⟩
    · obtain ⟨j,hj⟩ := exists_gt i
      obtain ⟨x,hx',hjx⟩ := hC.isCofinal j
      exact ((hall x hx' (hj.trans_le hjx)).trans (hb x)).not_ge ((Order.le_succ _).trans hbig) |>.elim
    have hti := hg.lt_iff_lt.mp ((lt_omegaStep _).trans_le ht')
    have hupp (j) (hj : j ∈ C) (hij : i < j) : t < j :=
      hg.lt_iff_lt.mp ((lt_finStep_succ _ _).trans (hall j hj hij))
    exact ⟨m,hmR,t,hti,fun h => (hupp t h hti).false,hupp,ht',hle,hν⟩
  left
  obtain ⟨D,hD,h⟩ := (not_closed_iff_club_pp hm hd hu hg hc hb he hθ
    ((Order.lt_succ _).trans ht)).mp hcl
  refine ⟨D,hD,fun i hi => ?_⟩
  obtain ⟨hl,hs,hpp⟩ := h i hi
  rw [add_eq_max hθ,max_eq_left (hco i hl)] at hpp
  exact ⟨hl,hs,hpp⟩

end InfinitaryCombinatorics.PCF
