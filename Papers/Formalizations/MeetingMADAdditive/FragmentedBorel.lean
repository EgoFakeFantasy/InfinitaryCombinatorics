import Formalizations.MeetingMADAdditive.Fragmented
import Formalizations.MeetingMADAdditive.Borel

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open scoped NNReal ENNReal

def fragmentedBoundCode {C : RowSystem} (φ : FragmentedNorm C) (K : ℕ) :
    Set (ℕ → Bool) :=
  {χ | ∀ n, φ.value n (rawPart C {i | χ i = true} n) ≤ (K : ℝ≥0)}

def rawPacketCylinder (W : Finset ℕ) : Set (ℕ → Bool) :=
  ⋂ i ∈ W, {χ | χ i = true}

theorem rawPacketCylinder_isOpen (W : Finset ℕ) :
    IsOpen (rawPacketCylinder W) := by
  unfold rawPacketCylinder
  apply isOpen_biInter_finset
  intro i hi
  change IsOpen ((fun χ : ℕ → Bool => χ i) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply i)

theorem mem_rawPacketCylinder {χ : ℕ → Bool} {W : Finset ℕ} :
    χ ∈ rawPacketCylinder W ↔ (↑W : Set ℕ) ⊆ {i | χ i = true} := by
  simp [rawPacketCylinder,Set.subset_def]

/-- An overweight finite row has a literal finite subpacket with
exactly its original norm, for arbitrary finite-row submeasures. -/
theorem finite_row_norm_packet {C : RowSystem} (φ : FragmentedNorm C)
    (X : Set ℕ) (n : ℕ) :
    ∃ W : Finset ℕ, (↑W : Set ℕ) ⊆ X ∧
      φ.value n (rawPart C (↑W : Set ℕ) n) = φ.value n (rawPart C X n) := by
  classical
  let F := rawPart C X n
  let W := F.image Subtype.val
  refine ⟨W,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact mem_rawPart.mp hx
  · have e : rawPart C (↑W : Set ℕ) n = F := by
      ext x
      rw [mem_rawPart]
      constructor
      · intro hx
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
        exact (Subtype.val_injective he) ▸ hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [e]

def BadNormPacket {C : RowSystem} (φ : FragmentedNorm C) (K : ℕ) :=
  {W : Finset ℕ // ∃ n, (K : ℝ≥0) < φ.value n (rawPart C (↑W : Set ℕ) n)}

theorem fragmentedBoundCode_compl {C : RowSystem} (φ : FragmentedNorm C) (K : ℕ) :
    (fragmentedBoundCode φ K)ᶜ = ⋃ W : BadNormPacket φ K, rawPacketCylinder W.val := by
  classical
  ext χ
  constructor
  · intro h
    change ¬ ∀ n, φ.value n (rawPart C {i | χ i = true} n) ≤ (K : ℝ≥0) at h
    push Not at h
    obtain ⟨n,hn⟩ := h
    obtain ⟨W,hW,he⟩ := finite_row_norm_packet φ {i | χ i = true} n
    exact mem_iUnion.mpr ⟨⟨W,n,he ▸ hn⟩,mem_rawPacketCylinder.mpr hW⟩
  · intro h
    obtain ⟨W,hW⟩ := mem_iUnion.mp h
    obtain ⟨n,hn⟩ := W.property
    intro hb
    exact hn.not_ge ((φ.mono n (rawPart_mono (mem_rawPacketCylinder.mp hW) n)).trans (hb n))

theorem fragmentedBoundCode_closed {C : RowSystem} (φ : FragmentedNorm C) (K : ℕ) :
    IsClosed (fragmentedBoundCode φ K) := by
  rw [← isOpen_compl_iff,fragmentedBoundCode_compl]
  exact isOpen_iUnion (fun W => rawPacketCylinder_isOpen W.val)

theorem fragmentedIdeal_Fsigma {C : RowSystem} (φ : FragmentedNorm C) :
    ∃ F : ℕ → Set (ℕ → Bool), (∀ K, IsClosed (F K)) ∧
      {χ | (fragmentedIdeal φ).Small (fun p => χ p = true)} = ⋃ K, F K := by
  refine ⟨fragmentedBoundCode φ,fragmentedBoundCode_closed φ,?_⟩
  ext χ
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨K,hK⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨K,fun n => (hM n).trans hK.le⟩
  · intro h
    obtain ⟨K,hK⟩ := mem_iUnion.mp h
    exact ⟨K,hK⟩

end Formalizations.MeetingMADAdditive