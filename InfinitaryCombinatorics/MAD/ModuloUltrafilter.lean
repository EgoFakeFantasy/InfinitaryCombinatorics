import InfinitaryCombinatorics.MAD.WidthUltrafilter
import InfinitaryCombinatorics.MAD.ArbitraryWidth

/-!
# Cluster points in a specified part of the remainder

View the mapped sequence as a sequence of principal ultrafilters.
Its values lie outside the countably compact set where we ask the
positive cluster point to be found. Only the cluster points of the
base ideal need to be taken there.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter FreeUltra Topology

variable {U : Set FreeUltra} {J : SetIdeal ℕ} {A : Set (Set ℕ)}
  {C : ℕ → Set ℕ} {Y : Set ℕ}

/-- Every member of the output ultrafilter has positive pullback
in the ideal extended by all the generators simultaneously. -/
theorem ADMod.cluster_in_remainder (ha : ADMod J A) (hc : IsCountablyCompact U)
    (p : ℕ → ℕ) (pos : Positive (generatedMod J A) Y)
    (base : ∀ B ⊆ Y, Positive J B → ∃ q ∈ U, ∀ V ∈ q.val, Positive J (B ∩ p ⁻¹' V)) :
    ∃ q ∈ U, ∀ V ∈ q.val, Positive (generatedMod J A) (Y ∩ p ⁻¹' V) := by
  let u (n : ℕ) : Ultrafilter ℕ := pure (p n)
  have compact := hc.image (continuous_subtypeVal : Continuous (Subtype.val : FreeUltra → _))
  have base' (B) (sub : B ⊆ Y) (big : Positive J B) :
      ∃ q ∈ Subtype.val '' U, ∀ V ∈ 𝓝 q, Positive J (B ∩ u ⁻¹' V) := by
    obtain ⟨q,hq,hits⟩ := base B sub big
    refine ⟨q.val,mem_image_of_mem _ hq,?_⟩
    intro V hv small
    obtain ⟨D,inc,op,mem⟩ := mem_nhds_iff.mp hv
    obtain ⟨_,⟨s,rfl⟩,inS,inside⟩ := ultrafilterBasis_is_basis.exists_subset_of_mem_open mem op
    apply hits s inS
    apply J.subset_small small
    exact fun n h => ⟨h.1,inc (inside (show u n ∈ {b : Ultrafilter ℕ | s ∈ b} from h.2))⟩
  obtain ⟨_,⟨q,hq,rfl⟩,hits⟩ := ha.generatedMod_cluster_in compact pos u base'
  exact ⟨q,hq,fun V hv => hits _ ((ultrafilter_isOpen_basic V).mem_nhds hv)⟩

/-- Remove all small fibers at once modulo finite error. This reduction
is applied to the entire generated ideal, including generators that
may themselves be positive fibers for the base. -/
theorem thin_small_fibers (hj : Admissible J) (hp : PositivePseudointersections J)
    (p : ℕ → ℕ) (pos : Positive J Y) (fibers : ∀ b, J.Small (· ∈ (Y ∩ p ⁻¹' {b} : Set ℕ))) :
    ∃ Z ⊆ Y, Positive J Z ∧ ∀ b, (Z ∩ p ⁻¹' {b}).Finite := by
  let D (b : ℕ) := Y ∩ p ⁻¹' {b}
  have small : SmallFamily J (range D) := by
    rintro _ ⟨b,rfl⟩
    exact fibers b
  have big : Positive (generatedMod J (range D)) Y := by
    rwa [generatedMod_eq_of_smallFamily small]
  obtain ⟨Z,sub,hit,thin⟩ := refine_fin_inter_of_countable hj hp (countable_range D) big
  exact ⟨Z,sub,hit,fun b =>
    (thin _ (mem_range_self b)).subset fun _ h => ⟨h.1,sub h.1,h.2⟩⟩

theorem ADMod.width_cluster_in_remainder (ha : ADMod (blockWidth C) A) (hc : IsCountablyCompact U)
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U)
    (p : ℕ → ℕ) (pos : Positive (generatedMod (blockWidth C) A) Y)
    (fibers : ∀ b, (generatedMod (blockWidth C) A).Small (· ∈ (Y ∩ p ⁻¹' {b} : Set ℕ))) :
    ∃ q ∈ U, ∀ V ∈ q.val, Positive (generatedMod (blockWidth C) A) (Y ∩ p ⁻¹' V) := by
  let L := generatedMod (blockWidth C) A
  have proper : L.IsProper := fun sm => pos (L.subset_small sm fun _ _ => trivial)
  have hj := blockWidth_admissible (C := C) (fun sm => proper (le_generatedMod _ A _ sm))
  obtain ⟨Z,sub,pz,fin⟩ := thin_small_fibers (generatedMod_admissible hj proper)
    (ha.generatedMod_pPlus hj (blockWidth_fsigma_any C).positivePseudointersections) p pos fibers
  obtain ⟨q,hq,good⟩ := ha.cluster_in_remainder hc p pz fun B inc big =>
    FreeUltra.width_cluster hc dense p big fun b =>
      (fin b).subset (inter_subset_inter inc Subset.rfl)
  exact ⟨q,hq,fun V hv sm => good V hv (L.subset_small sm (fun _ h => ⟨sub h.1,h.2⟩))⟩

end InfinitaryCombinatorics.MADTheory
