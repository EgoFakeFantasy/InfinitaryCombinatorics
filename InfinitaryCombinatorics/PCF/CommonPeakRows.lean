import InfinitaryCombinatorics.PCF.FixedPeakRow

/-!
# One stationary trace fixes unboundedly many row heights simultaneously
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- The input height is d+n+1, so every positive index beyond d is
tested. The output p n need not equal that input. -/
structure CommonPeakRows (k : Point δ → Cardinal.{u}) (S A : Set (Point δ))
    (d : ℕ) (p : ℕ → ℕ) : Prop where
  sub : A ⊆ S
  stationary : PcfProject.Stationary A
  lower : ∀ n, d+n+1 ≤ p n
  peak : ∀ i ∈ A, ∀ n, RowPeak k S i (d+n+1) (p n)
  fixed : ∀ i ∈ A, ∀ n, ∀ U, CutLaw A i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length (finStep (k i) (p n + 1)))
  bounded : ∀ i ∈ A, ∀ n, ∀ X ⊆ A, ∀ hi : i ∈ StrictLimitPoints X,
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (X ∩ Iio i) i hi.1))
      (length (finStep (k i) (p n + 1)))

theorem SelfRowCap.common_peaks (h : SelfRowCap k μ G S d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ p D, IsClub D ∧ CommonPeakRows k S (S ∩ D) d p := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hl (n : ℕ) : d < d+n+1 := Nat.lt_succ_of_le (Nat.le_add_right d n)
  choose p hpn F hF hf using fun n => h.peak hd hu hk hp hg hc (hl n)
  let D := ⋂ n, F n
  have hD : IsClub D := IsClub.iInter hcf hω hF
  have hmix (i) (hi : i ∈ S ∩ D) (n) : RowPeak k S i (d+n+1) (p n) :=
    hf n i ⟨hi.1,mem_iInter.mp hi.2 n⟩
  refine ⟨p,D,hD,inter_subset_left,stationary_inter_isClub hcf h.plateau.stationary hD,
    hpn,hmix,?_,?_⟩
  · intro i hi n U hU
    exact h.fixed_peak hk hp hg hc hi.1 (hl n) (hpn n) (hmix _ hi n)
      inter_subset_left (fun _ hj => (hmix _ hj n).1) hU
  intro i hi n X hx hX
  exact h.bounded_peak hk hp hg hc hi.1 (hl n) (hpn n) (hmix _ hi n)
    (hx.trans inter_subset_left) (fun _ hj => (hmix _ (hx hj) n).1) hX

end InfinitaryCombinatorics.PCF
