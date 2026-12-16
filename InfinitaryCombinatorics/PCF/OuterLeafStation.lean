import InfinitaryCombinatorics.PCF.OuterLeafRows

/-!
# A uniform pair of simultaneous direct and leaf cutoffs
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

theorem TracePlateau.outer_stationary (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀) (hf : FiniteRowClub k μ)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hbad : ¬ OmegaOneClub k μ) :
    ∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints E |
      Order.cof (Iio i) = ℵ₀ ∧ SharedOuterLeaves k G E i a R} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨D,hD,ha⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  obtain ⟨m,hS⟩ := hf.stationary_strict_ladders h.singular hd h.uncountable h.large h.below
    h.strict h.continuous he h.vertical hbad (stationary_inter_isClub hcf q.stationary hD)
  let S := {i ∈ StrictLimitPoints (E ∩ D) | Order.cof (Iio i) = ℵ₀ ∧
    (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ f c, StrictBlockLadder k (E ∩ D) i m f c}
  have aux (i) (hi : i ∈ S) : ∃ a R, SharedOuterLeaves k G E i a R := by
    obtain ⟨_,hci,_,_,f,c,p⟩ := hi
    exact p.outer_leaves h q hd hc hci hD ha
  choose! g r hr using aux
  obtain ⟨a,A,hA,hsA,heA⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hS
  obtain ⟨R,B,hB,hsB,heB⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω r hsA
  refine ⟨a,R,PcfProject.stationary_mono ?_ hsB⟩
  intro i hi
  have ht : i ∈ S := hA (hB hi)
  refine ⟨strictLimitPoints_mono inter_subset_left ht.1,ht.2.1,?_⟩
  rw [← show g i = a from heA (hB hi),← show r i = R from heB hi]
  exact hr i ht

end InfinitaryCombinatorics.PCF
