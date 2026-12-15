import InfinitaryCombinatorics.PCF.OmegaRowBound
import InfinitaryCombinatorics.PCF.PcfCutClub
import InfinitaryCombinatorics.PCF.JechGenerators

/-!
# A stationary lower bound from the finite row hypotheses

The spectral hypothesis on each finite row is global and below μ.
We use only positive finite levels, so that all factors are regular
even at limit cuts. We do not prescribe a cofinality at each limit.
The pp hypothesis is at the ω-step limits, not at the original kᵢ's.

Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- At each positive finite level a club yields only labels from
that row below μ. The target may use any index, not just a club point. -/
def FiniteRowClub (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, ∃ C : Set (Point δ), IsClub C ∧
    ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))

/-- Inside any prescribed club we can choose one stationary E and
one system of generators for the ω+1 row. A generator with label <μ
cofinal along E at i has label ≥ the ω+1 successor of kᵢ. -/
theorem FiniteRowClub.stationary_lower (hf : FiniteRowClub k μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D) :
    ∃ E ⊆ D, PcfProject.Stationary E ∧ (∀ i ∈ E, (k i).IsSingular) ∧
      ∃ B : Cardinal.{u} → Set (Point δ),
        (∀ ν, Generates (fun i => Order.succ (omegaStep (k i))) ν (B ν)) ∧
        CofinalGeneratorBound (fun i => Order.succ (omegaStep (k i))) k B E μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose C hC hrow using hf
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  have hall := IsClub.inter hcf hD (IsClub.inter hcf hlim (IsClub.iInter hcf hω hC))
  have hb (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  have hr := rowArray_regular hb
  have hprog := rowArray_progressive hb hp
  obtain ⟨B,hB⟩ := jech_9_5 hr hprog
  choose m hm using fun i => omegaStep_tail (hb i) hr hprog (hw i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (hB.generates _)
  obtain ⟨r,E,hE,hs,hconst⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω m (isClub_stationary hcf hall)
  have hsing (i) (hi : i ∈ E) : (k i).IsSingular :=
    hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ (hE hi).2.1) hu (hk i)
  refine ⟨E,fun i hi => (hE hi).1,hs,hsing,fun ν => (fun j => (j,0)) ⁻¹' B ν,
    fun ν => (hB.generates ν).comap (fun j => (j,0)) hr (fun i => (hp i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _))),?_⟩
  refine omega_row_lower hb hp hg hc hB (m := r) ?_ ?_ hsing ?_
  · intro j hj n hn
    exact hm j n ((show m j = r from hconst hj).trans_le hn)
  · intro n τ ht htcf
    exact hrow n τ ht (htcf.mono (fun j hj => mem_iInter.mp (hE hj).2.2 n))
  intro i hi
  exact hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ E) hi)) hu (hk i)

end InfinitaryCombinatorics.PCF
