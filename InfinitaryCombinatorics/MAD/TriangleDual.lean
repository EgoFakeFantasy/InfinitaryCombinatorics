import InfinitaryCombinatorics.MAD.ClosedGDeltaChain
import InfinitaryCombinatorics.MAD.TriangleReduction
import InfinitaryCombinatorics.MAD.TriangleProductPoint

/-!
# Dual ultrafilters for the triangular test

A decreasing sequence of positive sets admits one common ultrafilter
extending the dual ideal filter. For the triangle, injectivity on the
support ensures that the image ultrafilter is still free. The resulting
test is intersection of the image of the dual extension space with the
union of the prescribed chain loci.
-/

namespace InfinitaryCombinatorics
open Set Filter SetIdeal

namespace FreeUltra

variable {J : SetIdeal ℕ} {D : ℕ → Set ℕ}

/-- Extend the dual filter and all the levels at once. -/
theorem positive_chain_iff (hj : Admissible J) (dec : Antitone D) :
    (∀ n, Positive J (D n)) ↔
      ∃ p : FreeUltra, (p.val : Filter ℕ) ≤ dual J ∧ p ∈ chainLocus D := by
  constructor
  · intro pos
    let F (n : ℕ) := dual J ⊓ 𝓟 (D n)
    have down : Antitone F :=
      fun _ _ le => inf_le_inf_left _ (principal_mono.mpr (dec le))
    have directed : Directed (· ≥ ·) F :=
      fun m n => ⟨max m n,down (le_max_left m n),down (le_max_right m n)⟩
    have good (n : ℕ) : (F n).NeBot := by
      apply inf_principal_neBot_iff.mpr
      intro V hv
      rw [inter_comm]
      exact (positive_iff_meets J (D n)).mp (pos n) V hv
    have : NeBot (⨅ n, F n) := iInf_neBot_of_directed' directed good
    let q := Ultrafilter.of (⨅ n, F n)
    have under (n : ℕ) : (q : Filter ℕ) ≤ F n :=
      (Ultrafilter.of_le (⨅ i, F i)).trans (iInf_le F n)
    have le : (q : Filter ℕ) ≤ dual J := (under 0).trans inf_le_left
    have free : (q : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact le.trans fun s hs => hj.finite_small (a := sᶜ) hs
    exact ⟨⟨q,free⟩,le,fun n => le_principal_iff.mp ((under n).trans inf_le_right)⟩
  · rintro ⟨p,le,mem⟩ n small
    exact notMem_chainLocus_of_small (p := p) (A := D) (n := n) le small mem

theorem positive_preimages_iff (hj : Admissible J) (dec : Antitone D) (g : ℕ → ℕ) :
    (∀ n, Positive J (g ⁻¹' D n)) ↔
      ∃ p : FreeUltra, (p.val : Filter ℕ) ≤ dual J ∧ ∀ n, g ⁻¹' D n ∈ p.val :=
  positive_chain_iff (D := fun n => g ⁻¹' D n) hj fun _ _ le => preimage_mono (dec le)

end FreeUltra

namespace SetIdeal.Triangular

/-- All free ultrafilters extending the dual of the triangular ideal. -/
def sigmaPoints : Set FreeUltra := {p | (p.val : Filter ℕ) ≤ dual W}

theorem isClosed_sigmaPoints : IsClosed sigmaPoints := by
  have eq : sigmaPoints = ⋂ s ∈ (dual W).sets, FreeUltra.shadow s := by
    ext p
    rw [mem_iInter₂]
    exact Filter.le_def (f := (p.val : Filter ℕ)) (g := dual W)
  rw [eq]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => (FreeUltra.clopen s).1

theorem isCompact_sigmaPoints : IsCompact sigmaPoints := by
  let : CompactSpace FreeUltra := FreeUltra.compactSpace
  exact isClosed_sigmaPoints.isCompact

theorem productPoint_mem_sigmaPoints (u v : FreeUltra) :
    FreeUltra.productPoint u v ∈ sigmaPoints :=
  FreeUltra.productPoint_le_dual_W u v

variable {D : ℕ → Set ℕ} {g : ℕ → ℕ}

theorem positive_preimages_iff (dec : Antitone D) (g : ℕ → ℕ) :
    (∀ n, Positive W (g ⁻¹' D n)) ↔
      ∃ p : FreeUltra, (p.val : Filter ℕ) ≤ dual W ∧ ∀ n, g ⁻¹' D n ∈ p.val :=
  FreeUltra.positive_preimages_iff admissible_W dec g

/-- Values off the support do not affect escape from finite sets. -/
theorem tendsto_dual_W (inj : support.InjOn g) : Tendsto g (dual W) atTop := by
  rw [← Nat.cofinite_eq_atTop]
  refine tendsto_def.mpr fun V hv => ?_
  have fin : ((g ⁻¹' V)ᶜ ∩ support).Finite :=
    (mem_cofinite.mp hv).of_injOn (f := g) (fun _ h => h.1) (inj.mono inter_subset_right)
  exact (mem_dual W _).mpr (small_of_on (admissible_W.finite_small fin) Subset.rfl)

/-- The restriction of the Stone–Čech extension of g to the dual points. -/
def imagePoint (inj : support.InjOn g) (p : sigmaPoints) : FreeUltra :=
  ⟨Ultrafilter.map g p.val.val,(tendsto_dual_W inj).mono_left p.property⟩

theorem mem_imagePoint (inj : support.InjOn g) (p : sigmaPoints) (V : Set ℕ) :
    V ∈ (imagePoint inj p).val ↔ g ⁻¹' V ∈ p.val.val := Iff.rfl

theorem continuous_imagePoint (inj : support.InjOn g) : Continuous (imagePoint inj) := by
  refine continuous_def.mpr fun V op => isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨s,hs,sub⟩ := FreeUltra.local_basis op (show imagePoint inj p ∈ V from hp)
  have opened : IsOpen {q : sigmaPoints | g ⁻¹' s ∈ q.val.val} :=
    (FreeUltra.clopen (g ⁻¹' s)).2.preimage continuous_subtypeVal
  exact mem_of_superset (opened.mem_nhds hs) fun q hq =>
    sub (show imagePoint inj q ∈ FreeUltra.shadow s from hq)

theorem positive_preimages_iff_imagePoint (dec : Antitone D) (inj : support.InjOn g) :
    (∀ n, Positive W (g ⁻¹' D n)) ↔
      ∃ p : sigmaPoints, imagePoint inj p ∈ FreeUltra.chainLocus D := by
  rw [positive_preimages_iff dec g]
  exact ⟨fun ⟨p,le,all⟩ => ⟨⟨p,le⟩,all⟩,fun ⟨p,all⟩ => ⟨p.val,p.property,all⟩⟩

/-- A single chain works at every level exactly when its locus is hit by
the image of a dual point. No disjointness between loci is needed. -/
theorem exists_positive_preimages_iff {ι : Type*} {B : ι → ℕ → Set ℕ}
    (dec : ∀ i, Antitone (B i)) (inj : support.InjOn g) :
    (∃ i, ∀ n, Positive W (g ⁻¹' B i n)) ↔
      (range (imagePoint inj) ∩ ⋃ i, FreeUltra.chainLocus (B i)).Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨p,hp⟩ := (positive_preimages_iff_imagePoint (dec i) inj).mp hi
    exact ⟨imagePoint inj p,mem_range_self p,mem_iUnion.mpr ⟨i,hp⟩⟩
  · rintro ⟨_,⟨p,rfl⟩,hit⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hit
    exact ⟨i,(positive_preimages_iff_imagePoint (dec i) inj).mpr ⟨p,hi⟩⟩

end SetIdeal.Triangular
end InfinitaryCombinatorics
