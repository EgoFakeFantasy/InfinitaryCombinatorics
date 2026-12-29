import InfinitaryCombinatorics.Filters.RowPower
import InfinitaryCombinatorics.MAD.Laflamme

/-!
# Cantor codes for Rudin–Keisler images and countable row powers

Precomposition is continuous even for maps with infinite fibres.
Taking all rows adds one countable intersection to a closed cover.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set MeasureTheory

private theorem continuous_reindex (f : ℕ → ℕ) :
    Continuous (fun (x : ℕ → Bool) n => x (f n)) :=
  continuous_pi fun n => continuous_apply (f n)

theorem RudinKeisler.fsigma {J K : SetIdeal ℕ} (h : RudinKeisler J K)
    (hf : FSigma K) : FSigma J := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨F,hF,eq⟩ := hf
  let g := fun (x : ℕ → Bool) n => x (f n)
  refine ⟨fun n => g ⁻¹' F n,fun n => (hF n).preimage (continuous_reindex f),?_⟩
  change g ⁻¹' codes K = _
  rw [eq,preimage_iUnion]

theorem codes_rowPower (e : ℕ ≃ ℕ × ℕ) (J : SetIdeal ℕ) :
    codes (rowPower e J) = ⋂ i : ℕ, (fun (x : ℕ → Bool) j => x (e.symm (i,j))) ⁻¹' codes J := by
  ext x
  rw [mem_iInter]
  exact rowPower_small e J {n | x n = true}

theorem rowPower_borel (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ} (h : MeasurableSet (codes J)) :
    MeasurableSet (codes (rowPower e J)) := by
  rw [codes_rowPower]
  exact MeasurableSet.iInter fun i =>
    h.preimage (continuous_reindex (fun j => e.symm (i,j))).measurable

/-- The same explicit Fσδ presentation as in `IsSubmeasure.exh_fsigma_delta`. -/
theorem rowPower_fsigma_delta (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ} (h : FSigma J) :
    ∃ F : ℕ → ℕ → Set (ℕ → Bool), (∀ i n, IsClosed (F i n)) ∧
      codes (rowPower e J) = ⋂ i, ⋃ n, F i n := by
  obtain ⟨F,hF,eq⟩ := h
  refine ⟨fun i n => (fun (x : ℕ → Bool) j => x (e.symm (i,j))) ⁻¹' F n,
    fun i n => (hF n).preimage (continuous_reindex (fun j => e.symm (i,j))),?_⟩
  simp only [codes_rowPower,eq,preimage_iUnion]

end InfinitaryCombinatorics.SetIdeal
