import InfinitaryCombinatorics.PCF.FiniteBandTest

/-!
# A genuine cofinal window with a prescribed finite terminal value

Only a finite band of lower generators must be removed. A
positive test for the upper label survives unchanged on the
remaining window, including under every further tail law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

/-- Small means bounded on X below i. Retain the ambient coordinates. -/
def cutWindow (X : Set (Point δ)) (i : Point δ) (hi : ∃ t, t < i) : Ideal (Point δ) where
  Small P := ∃ t < i, ∀ j ∈ X, t < j → ¬ P j
  empty_small := ⟨hi.choose,hi.choose_spec,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨t,ht,h⟩ hs
    exact ⟨t,ht,fun j hj hl hm => h j hj hl (hs _ hm)⟩
  union_small := by
    rintro _ _ ⟨t,ht,h⟩ ⟨s,hs,h'⟩
    refine ⟨max t s,max_lt ht hs,?_⟩
    rintro j hj hm (ha|hb)
    · exact h j hj ((le_max_left _ _).trans_lt hm) ha
    exact h' j hj ((le_max_right _ _).trans_lt hm) hb

theorem cutWindow.law {hi : ∃ t, t < i} (hu : U.IsUltrafilterDual)
    (hl : (cutWindow X i hi).Le U) (hX : X ⊆ C ∩ Iio i) :
    CutLaw C i U ∧ U.Eventually X := by
  have hx : U.Eventually X :=
    hl _ ⟨hi.choose,hi.choose_spec,fun _ hj _ hn => hn hj⟩
  exact ⟨⟨hu,U.eventually_mono hx (fun _ hj => hX hj),fun j hj =>
    hl _ ⟨j,hj,fun _ _ ht hn => hn ht⟩⟩,hx⟩

theorem cutWindow.positive {hi : ∃ t, t < i} (hu : CutLaw C i U) (hx : U.Eventually X) :
    (cutWindow X i hi).IsProper := by
  rintro ⟨t,ht,h⟩
  exact hu.ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and hx (hu.finalSeg t ht))
      fun j hj => h j hj.1 hj.2 trivial)

theorem CutLaw.window (h : CutLaw C i U) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hi' : ∃ t, t < i) (hs : (k i).IsSingular)
    {m : ℕ}
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length (finStep (k i) (m+1)))) :
    ∃ X ⊆ C ∩ Iio i, U.Eventually X ∧
      ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow X i hi').Le V →
        HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep (k i) (m+1))) := by
  let a := horizontalRow k 0
  have hr (j) : (a j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) : #(Point δ) < a j := (hp j).trans (base_lt_horizontalRow k 0 j)
  obtain ⟨B,hB⟩ := jech_9_5 hr hp'
  let τ := finStep (k i) (m+1)
  have ho := (aboveFiniteBand.eventually_iff hr hp' hB h.ultra ht
    (lt_finStep_succ _ _) m).mpr (finStep_strictMono _ (Nat.lt_succ_self _))
  have hb := (h.ultra.small_or_compl_small (B τ)).resolve_left
    (ultra_generator hr hp' (hB.generates τ) h.ultra ht)
  let X := {j ∈ C ∩ Iio i | j ∈ B τ ∧ aboveFiniteBand B (k i) m j}
  have hx : X ⊆ C ∩ Iio i := fun _ hj => hj.1
  refine ⟨X,hx,U.eventually_and h.sites (U.eventually_and hb ho),?_⟩
  intro V hv hl
  obtain ⟨hV,he⟩ := cutWindow.law hv hl hx
  obtain ⟨ρ,_,ht'⟩ := ultra_tcf_indexed hr hv
  have hρ := hV.lower hc hg hi hs hr (base_lt_horizontalRow k 0) ht'
  have hlo := (aboveFiniteBand.eventually_iff hr hp' hB hv ht' hρ m).mp
    (V.eventually_mono he fun _ hj => hj.2.2)
  have hhi : ρ ≤ τ := hB.tcf_le_of_mem hv ht' (V.eventually_mono he fun _ hj => hj.2.1)
  have heq : ρ = τ := le_antisymm hhi (by
    unfold τ
    rw [finStep_succ]
    exact Order.succ_le_iff.mpr hlo)
  rw [heq] at ht'
  exact ht'

end InfinitaryCombinatorics.PCF
