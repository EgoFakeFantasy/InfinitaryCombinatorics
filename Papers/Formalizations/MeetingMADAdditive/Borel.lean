import Formalizations.MeetingMADAdditive.Presentation

/-! Exact finite row witnesses for the additive fragmented F-sigma code. -/
namespace Formalizations.MeetingMADAdditive
open Set Finset
open InfinitaryCombinatorics.SetIdeal
open scoped NNReal ENNReal

abbrev AdditiveCode (C : RowSystem) := Point C → Bool

def decode {C : RowSystem} (χ : AdditiveCode C) : Set (Point C) := {p | χ p = true}

def boundCode (C : RowSystem) (w : Point C → ℝ≥0) (K : ℕ) :
    Set (AdditiveCode C) :=
  {χ | ∀ n, rowMass C w (decode χ) n ≤ (K : ℝ≥0)}

def BadMassPacket (C : RowSystem) (w : Point C → ℝ≥0) (K : ℕ) :=
  {W : Finset (Point C) // ∃ n, (K : ℝ≥0) < rowMass C w (↑W : Set (Point C)) n}

def packetCylinder {C : RowSystem} (W : Finset (Point C)) : Set (AdditiveCode C) :=
  ⋂ p ∈ W, {χ | χ p = true}

theorem packetCylinder_isOpen {C : RowSystem} (W : Finset (Point C)) :
    IsOpen (packetCylinder W) := by
  unfold packetCylinder
  apply isOpen_biInter_finset
  intro p hp
  change IsOpen ((fun χ : AdditiveCode C => χ p) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply p)

theorem mem_packetCylinder {C : RowSystem} {χ : AdditiveCode C}
    {W : Finset (Point C)} :
    χ ∈ packetCylinder W ↔ (↑W : Set (Point C)) ⊆ decode χ := by
  simp [packetCylinder,decode,Set.subset_def]

/-- The actual finite points in one row determine its exact mass.
The chosen packet includes no point not in the original set. -/
theorem finite_row_mass_packet {C : RowSystem} (w : Point C → ℝ≥0)
    (X : Set (Point C)) (n : ℕ) :
    ∃ W : Finset (Point C), (↑W : Set (Point C)) ⊆ X ∧
      rowMass C w (↑W : Set (Point C)) n = rowMass C w X n := by
  classical
  let R := rowPart C X n
  let W := R.image (tag : Row C n → Point C)
  refine ⟨W,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact mem_rowPart.mp hx
  · rw [rowMass_eq_part,rowMass_eq_part]
    have eq : rowPart C (↑W : Set (Point C)) n = R := by
      ext x
      rw [mem_rowPart]
      constructor
      · intro hx
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
        exact (tag_injective C n he) ▸ hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [eq]

theorem boundCode_compl (C : RowSystem) (w : Point C → ℝ≥0) (K : ℕ) :
    (boundCode C w K)ᶜ = ⋃ W : BadMassPacket C w K, packetCylinder W.val := by
  classical
  ext χ
  constructor
  · intro h
    change ¬ ∀ n, rowMass C w (decode χ) n ≤ (K : ℝ≥0) at h
    push Not at h
    obtain ⟨n,hn⟩ := h
    obtain ⟨W,hW,he⟩ := finite_row_mass_packet w (decode χ) n
    refine mem_iUnion.mpr ⟨⟨W,n,he ▸ hn⟩,mem_packetCylinder.mpr hW⟩
  · intro h
    obtain ⟨W,hW⟩ := mem_iUnion.mp h
    obtain ⟨n,hn⟩ := W.property
    intro he
    exact hn.not_ge ((rowMass_mono w (mem_packetCylinder.mp hW) n).trans (he n))

theorem boundCode_closed (C : RowSystem) (w : Point C → ℝ≥0) (K : ℕ) :
    IsClosed (boundCode C w K) := by
  rw [← isOpen_compl_iff,boundCode_compl]
  exact isOpen_iUnion (fun W => packetCylinder_isOpen W.val)

theorem additiveIdeal_Fsigma (C : RowSystem) (w : Point C → ℝ≥0) :
    ∃ F : ℕ → Set (AdditiveCode C), (∀ K, IsClosed (F K)) ∧
      {χ | (additiveIdeal C w).Small (fun p => χ p = true)} = ⋃ K, F K := by
  refine ⟨boundCode C w,boundCode_closed C w,?_⟩
  ext χ
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨K,hK⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨K,fun n => (hM n).trans hK.le⟩
  · intro h
    obtain ⟨K,hK⟩ := mem_iUnion.mp h
    exact ⟨K,hK⟩

theorem naturalAdditiveIdeal_Fsigma (C : RowSystem) (w : ℕ → ℝ≥0) :
    ∃ F : ℕ → Set (ℕ → Bool), (∀ K, IsClosed (F K)) ∧
      {χ | (naturalAdditiveIdeal C w).Small (fun p => χ p = true)} = ⋃ K, F K := by
  let e (χ : ℕ → Bool) : AdditiveCode C := fun p => χ p.val.2
  have he : Continuous e := continuous_pi (fun p => continuous_apply p.val.2)
  obtain ⟨F,hF,heq⟩ := additiveIdeal_Fsigma C (fun p => w p.val.2)
  refine ⟨fun K => e ⁻¹' F K,fun K => (hF K).preimage he,?_⟩
  change e ⁻¹' {χ | (additiveIdeal C (fun p => w p.val.2)).Small (fun p => χ p = true)} = _
  rw [heq,preimage_iUnion]

end Formalizations.MeetingMADAdditive