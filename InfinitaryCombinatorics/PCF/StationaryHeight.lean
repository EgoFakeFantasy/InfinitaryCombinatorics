import InfinitaryCombinatorics.PCF.NormalBlocks

/-!
# Realizing normal bounds by a law on the given trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- Realize a low value on the given stationary trace. The original
profile can have arbitrary regular values away from this trace. -/
theorem NormalHeight.stationary (hF : NormalHeight F)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ) (hm : μ.IsSingular)
    (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (he : ∀ ρ < μ, ∃ t, ∀ j ≥ t, ρ < k j)
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, δ < b i)
    (hx : ∀ j ∈ S, k j < b j ∧ b j < μ ∧ b j ≤ F (k j))
    (hs : PcfProject.Stationary S) :
    ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ U.Eventually S ∧
      (pointNS hd hu).Le U ∧ ∃ ν, ν.IsRegular ∧ ν ≤ F μ ∧
        HasTrueCofinality (frame b U) (length ν) := by
  classical
  let d (j) := if j ∈ S then b j else Order.succ δ
  have eq (j) (hj : j ∈ S) : d j = b j := if_pos hj
  have hr' (j) : (d j).IsRegular := by
    unfold d
    split
    · exact hr _
    exact isRegular_succ hd.aleph0_le
  have hp' (j) : #(Point δ) < d j := by
    rw [mk_ord_toType]
    unfold d
    split
    · exact hp _
    exact Order.lt_succ _
  have hb' (j) : d j < μ := by
    unfold d
    split
    · exact (hx j ‹_›).2.1
    exact hm.isSuccLimit.succ_lt hl
  let K := (pointNS hd hu).localize S
  have hj : K.IsProper := (Ideal.localize_isProper_iff _ _).mpr
    (fun h => (nonstationary_iff_not_stationary S).mp h hs)
  have hS : K.Eventually S := (pointNS hd hu).subset_small
    (pointNS hd hu).empty_small fun _ h => h.1 h.2
  have ho := (pointNS hd hu).le_localize S
  obtain ⟨ν,hν,_,⟨U,hU,hu',h⟩,B,_,hB,ht⟩ := least_cofinality_extension hr' hp' hj
  have hsu := hu' _ hS
  refine ⟨U,hU,hsu,Ideal.le_trans ho hu',ν,hν,?_,
    tcf_of_eventual_eq hr' hr hU.1 hν (U.eventually_mono hsu eq) h⟩
  refine hF.bound hd hu hl hm hk hc hr' hb' hB
    (((pointNS_normal hd hu).localize S).localize B) ?_ ?_ hν ht
  · intro ρ hρ
    obtain ⟨t,ht'⟩ := he ρ hρ
    have ht'' : (pointNS hd hu).Eventually fun j => t ≤ j :=
      (pointNS_normal hd hu).2 _ ⟨_,isClub_Ici t,fun _ hle hnot => hnot hle⟩
    apply K.le_localize B
    apply K.eventually_mono (K.eventually_and hS (ho _ ht''))
    rintro j ⟨hj,hj'⟩
    exact ((ht' j hj').trans (hx j hj).1).trans_eq (eq j hj).symm
  exact K.le_localize B _ (K.eventually_mono hS fun j hj =>
    (eq j hj).trans_le (hx j hj).2.2)

end InfinitaryCombinatorics.PCF
