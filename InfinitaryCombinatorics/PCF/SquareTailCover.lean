import InfinitaryCombinatorics.PCF.SquareSampleArray

/-!
# Finite protection on an original terminal tail, not just a selected support
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem squareTailCover (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hi : i ∈ StrictLimitPoints C) (hl : ¬ SquareTall k C i) :
    ∃ a < i, ∃ N : ℕ, ∀ j ∈ C, a < j → j < i →
      ∃ n < N, (j,0) ∈ G (squareCode (k i) n) := by
  classical
  have h (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ C) hi)
  let J := cutWindow (C ∩ Iio i) i hi.1
  let Q (n : ULift.{u} ℕ) (t : Point δ) := (t,0) ∈ G (squareCode (k i) n.down)
  have hex : ∃ A : Finset (ULift.{u} ℕ), J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset (ULift.{u} ℕ)) :
        (J.extendBy (finitePredicateUnion Q A)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun h' => hn ⟨A,h'⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    have hW := (cutWindow.law hw hle (C := C) Subset.rfl).1
    have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h (j,0)
    obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed hr hw
    have hgt := hW.lower hc hg hi' (hc.singular hg hi' hu (hk i)) hr
      (base_lt_horizontalRow k 0) hv
    have hle' : ν ≤ omegaSquareStep (k i) := le_of_not_gt fun hx => hl ⟨ν,hx,W,hW,hv⟩
    obtain ⟨n,rfl⟩ := squareCode_of_regular (h i) hν hgt hle'
    exact (hw.small_iff_not_eventually _).mp (hsm ⟨n⟩) (squareSample_hit h hp hG hw hv)
  obtain ⟨A,a,ha,hcover⟩ := hex
  refine ⟨a,ha,A.sup ULift.down + 1,?_⟩
  intro j hj hx hj'
  obtain ⟨n,hn,hn'⟩ := not_not.mp (hcover j ⟨hj,hj'⟩ hx)
  exact ⟨n.down,Nat.lt_succ_of_le (Finset.le_sup (f := ULift.down) hn),hn'⟩

end InfinitaryCombinatorics.PCF
