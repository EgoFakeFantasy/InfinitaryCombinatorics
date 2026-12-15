import InfinitaryCombinatorics.PCF.TailCapture
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# The new cut and its exact cofinality

When the new limit is above its own cofinality it is singular and
the original list itself carries τ modulo bounded. A regular limit
is recorded separately: in that case the width may equal the limit.
Neither a bound for interval spectra nor a transitivity theorem at
non-progressive width is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {κ θ τ : Cardinal.{u}}
  {U : Ideal I} {P : (I → ℕ) → Prop} {r : I → ℕ → A}
  {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}

/-- The limit records a genuine uncountable cut when U is countably
incomplete. At a singular cut the outer scale is on the original
increasing factors b, with the unmodified order-tail ideal. -/
theorem RisingSpectrum.limit (h : RisingSpectrum a r U P κ θ τ f b) (hθ : θ.IsRegular) :
    ∃ χ, χ.ord.cof = θ ∧ χ ≤ τ ∧ Factors b χ ∧
      ((χ = θ ∧ Order.IsSuccLimit χ) ∨
        (θ < χ ∧ χ.IsSingular ∧ χ < τ ∧
          HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ))) := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let χ := ⨆ i, b i
  have hb (i) : b i < χ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (h.strict hj).trans_le (le_ciSup Cardinal.bddAbove_of_small j)
  have he (ν) (hν : ν < χ) : ∃ i, ν < b i := by
    by_contra! hn
    exact hν.not_ge (ciSup_le hn)
  have hs : Factors b χ := by
    refine ⟨h.regular,hb,fun ν hν => ?_⟩
    obtain ⟨i,hi⟩ := he ν hν
    exact ⟨i,fun j hj => hi.trans_le (h.strict.monotone hj)⟩
  have hc := (cof_ord_of_cardinal_sequence h.strict hb he).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  refine ⟨χ,hc,ciSup_le (fun i => (h.lower i).le),hs,?_⟩
  have hle : θ ≤ χ := hc.symm.trans_le ((Ordinal.cof_le_card χ.ord).trans_eq (card_ord χ))
  rcases hle.eq_or_lt with eq|lt
  · left
    refine ⟨eq.symm, (isLUB_ciSup (f := b) Cardinal.bddAbove_of_small).isSuccLimit_of_notMem (range_nonempty _) ?_⟩
    rintro ⟨i,hi⟩
    exact (hb i).ne hi
  right
  have hw : #(Point θ) < χ := (mk_ord_toType _).trans_lt lt
  obtain ⟨_,ht⟩ := tail_tcf_of_eventual_capture h.regular (hs.tend _ hw)
    (fun S hS => (h.captures S hS).onSupport)
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter (Point θ))).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact ⟨lt,⟨hθ.aleph0_le.trans lt.le,(hc.trans_lt lt).ne⟩,
    hs.tail_lower hw hj (fun i => tail_eventually_iff.mpr ⟨i,fun _ h => h⟩) ht,ht⟩

end InfinitaryCombinatorics.PCF
