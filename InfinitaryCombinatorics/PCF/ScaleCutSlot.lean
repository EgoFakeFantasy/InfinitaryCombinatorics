import InfinitaryCombinatorics.PCF.ScaleCutStationary

/-!
# A large exact cut identifies a strictly earlier reading on the same law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- If a cut cofinality profile is not below the bases, a finite choice
of its actual cofinalities identifies an earlier row, on the same law.
The strict endpoint comes from the *given* value of the scale at z. -/
theorem ScaleCut.slot {n : ℕ}
    {s : Point τ → Section (fun j => finStep (k j) (n+1))}
    (h : ScaleCut K s z g) (p : RowScale K s)
    (hu : K.IsUltrafilterDual) (hk : ∀ j, ℵ₀ ≤ k j)
    (hs : K.Eventually fun j => (k j).IsSingular)
    (hr : ν.IsRegular) (hz : Order.cof (Iio z) = ν)
    (hl : K.Eventually fun j => k j ≤ (g j).cof) :
    ∃ m < n, HasTrueCofinality (frame (fun j => finStep (k j) (m+1)) K) (length ν) := by
  classical
  obtain ⟨q,hq,_,hex⟩ := h.subsequence p hr hz
  obtain ⟨x⟩ := point_nonempty hr
  letI : Nonempty (Iio z) := ⟨q x⟩
  let P (m : ℕ) (j : I) := (g j).cof = finStep (k j) (m+1)
  have hslot : K.Eventually fun j => ∃ m ∈ Finset.range n, P m j := by
    apply K.eventually_mono (K.eventually_and hl (K.eventually_and hs (h.bound p)))
    intro j hj
    have hreg : (g j).cof.IsRegular :=
      ⟨(hk j).trans hj.1,(Ordinal.cof_ord_cof _).ge⟩
    have hlt := hj.1.lt_of_ne fun h' => hj.2.1.not_isRegular (h'.symm ▸ hreg)
    obtain ⟨m,hm⟩ := mem_finStep_interval hlt
      (Order.lt_succ_iff.mp (show (g j).cof < Order.succ (finStep (k j) n) from
        (hj.2.2.trans_eq (finStep_succ _ _))))
    exact ⟨m.val,Finset.mem_range.mpr m.isLt,hm⟩
  obtain ⟨m,hm,hP⟩ := hu.exists_eventually_of_finset_cover (P := P) (Finset.range n) hslot
  let B j := finStep (k j) (m+1)
  have hB j : (B j).IsRegular := finStep_regular (hk j) m
  let t j := if P m j then g j else (B j).ord
  have ht j : (t j).cof = B j := by
    by_cases hh : P m j
    · simpa only [t,if_pos hh] using (show (g j).cof = B j from hh)
    simpa only [t,if_neg hh] using (hB j).cof_ord
  have he := hex.congr (h := t) (K.eventually_mono hP fun j h' => (if_pos h').symm)
  have hi : OrdinalProduct.Increasing K (fun x => ordinalRows s (q x).val) :=
    fun _ _ h' => p.ord_inc (hq h')
  have hv := he.tcf hu.isProper hr hi (fun j => (hB j).aleph0_le.trans_eq (ht j).symm)
  rw [funext ht] at hv
  exact ⟨m,Finset.mem_range.mp hm,hv⟩

end InfinitaryCombinatorics.PCF
