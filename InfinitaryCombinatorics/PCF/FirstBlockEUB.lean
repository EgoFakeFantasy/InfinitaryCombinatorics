import InfinitaryCombinatorics.PCF.FirstBlockFloor

/-!
# Omitted cofinalities force low coordinates over the original ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}

/-- A single ultra extension detecting failure would read the omitted
cofinality on one of the *same* earlier rows. -/
theorem StationRowLadder.low_of_omitted
    (w : StationRowLadder k S i (fun _ _ => True) (fun m _ => m+1) e b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, (k (e m)).IsSingular)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hv : ν.IsRegular) (ho : ∀ m < n, b m ≠ ν)
    {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    (p : RowScale K s) {z : Point τ} (hz : Order.cof (Iio z) = ν)
    {g : Point δ → Ordinal.{u}} (hc : ScaleCut K s z g) :
    K.Eventually fun j => (g j).cof < k j := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra K {j | ¬ (g j).cof < k j}).mp hn
  have he' : ((Ideal.finiteSet ℕ).pushforward e).Le U := fun A hA => hle _ (he A hA)
  have hs' : U.Eventually fun j => (k j).IsSingular :=
    he' _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  obtain ⟨q,_,_⟩ := fundamental hz.symm
  obtain ⟨x⟩ := point_nonempty hv
  letI : Nonempty (Iio z) := ⟨q x⟩
  have hc' : ScaleCut U s z g := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U s := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,hl⟩ := p.cofinal y
    exact ⟨l,hle _ hl⟩
  obtain ⟨m,hm,ht⟩ := hc'.slot p' hu hk hs' hv hz (U.eventually_mono hg
    fun _ hj => le_of_not_gt hj)
  exact ho m hm (unique_tcf _ (w.stable U hu he' m) ht)

end InfinitaryCombinatorics.PCF
