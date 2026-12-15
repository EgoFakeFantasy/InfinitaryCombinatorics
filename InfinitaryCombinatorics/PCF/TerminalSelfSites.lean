import InfinitaryCombinatorics.PCF.CommonPeakRows

/-!
# A uniform platform cut from the unshifted terminal addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Fixed terminal addresses are needed here. A right-shifted address
need not have a finite height over its source coordinate. -/
theorem RecurrentPrefixTower.self_cap (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d, SelfRowCap k μ G S d := by
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hAE := ha.sub.trans (h.sub.trans hq)
  have hst : PcfProject.Stationary (⋃ n, A ∩ P n) := by
    refine stationary_mono ?_ hA
    intro j hj
    obtain ⟨n,hn⟩ := hR.levels.cover _ (hR.sub (he (hAE hj)))
    exact mem_iUnion.mpr ⟨n,hj,hn⟩
  obtain ⟨n,hn⟩ := exists_stationary_of_stationary_iUnion_of_small hcf hω hst
  have hP := hR.levels.level n
  have hcap : TracePlateau k μ G (A ∩ P n) (r n) :=
    ⟨hn,fun _ hj => hP.singular _ hj.2,
      fun l τ ht hs => hP.rows l τ ht (hs.mono inter_subset_right),
      fun _ hj => hP.tail _ hj.2⟩
  refine ⟨A ∩ P n,inter_subset_left,r n,hcap,hR.system,
    fun _ hj => hR.limits _ (he (hAE hj.1)),?_,?_⟩
  · intro i hi
    have heq : horizontalRow k 0 i = b i := ha.value _ hi.1
    exact heq.trans_lt (h.table.active i (h.active (ha.sub hi.1))).below
  intro i hi j hj hji
  have heq : horizontalRow k 0 i = b i := ha.value _ hi.1
  rw [heq]
  exact (h.table.active i (h.active (ha.sub hi.1))).cover _ (hAE hj.1) hji

end InfinitaryCombinatorics.PCF
