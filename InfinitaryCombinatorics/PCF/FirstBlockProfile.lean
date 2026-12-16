import InfinitaryCombinatorics.PCF.FirstBlockEUB

/-!
# Real below-base products from stationary scale cuts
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

open OrdinalProduct

/-- Normalize on the exceptional coordinates only. The exact bound,
including the prescribed initial segment of the scale, is unchanged
modulo K. Its actual cofinalities give a true K-product. -/
theorem ScaleCut.low_profile {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    {z : Point τ} {g : Point δ → Ordinal.{u}}
    (hc : ScaleCut K s z g) (p : RowScale K s)
    (hj : K.IsProper) (hk : ∀ j, ℵ₀ < k j)
    (hv : ν.IsRegular) (hz : Order.cof (Iio z) = ν)
    (ha : ∀ ρ < k i, K.Eventually fun j => ρ < (g j).cof)
    (hl : K.Eventually fun j => (g j).cof < k j) :
    ∃ d, ScaleCut K s z d ∧
      (∀ j, (d j).cof.IsRegular ∧ (d j).cof < k j) ∧
      (∀ ρ < k i, K.Eventually fun j => ρ < (d j).cof) ∧
      HasTrueCofinality (frame (fun j => (d j).cof) K) (length ν) := by
  classical
  let P (j) := ℵ₀ < (g j).cof ∧ (g j).cof < k j
  let d (j) := if P j then g j else (ℵ₀ : Cardinal.{u}).ord
  have he : K.Eventually fun j => g j = d j :=
    K.eventually_mono (K.eventually_and (ha _ (hk i)) hl) fun _ h => (if_pos h).symm
  have hd : ScaleCut K s z d := ExactUpper.congr hc he
  have hsize (j) : ℵ₀ ≤ (d j).cof ∧ (d j).cof < k j := by
    by_cases hj : P j
    · simpa only [d,if_pos hj] using And.intro hj.1.le hj.2
    · simpa only [d,if_neg hj,isRegular_aleph0.cof_ord] using And.intro (le_refl ℵ₀) (hk j)
  obtain ⟨q,hq,_,hex⟩ := hd.subsequence p hv hz
  have hi : OrdinalProduct.Increasing K (fun x => ordinalRows s (q x).val) :=
    fun _ _ h => p.ord_inc (hq h)
  refine ⟨d,hd,fun j => ⟨⟨(hsize j).1,(Ordinal.cof_ord_cof _).ge⟩,(hsize j).2⟩,?_,
    hex.tcf hj hv hi (fun j => (hsize j).1)⟩
  exact fun ρ hρ => K.eventually_mono (K.eventually_and (ha _ hρ) he)
    fun _ h => h.1.trans_eq (congrArg Ordinal.cof h.2)

end InfinitaryCombinatorics.PCF
