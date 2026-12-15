import InfinitaryCombinatorics.PCF.KernelRejectedTests

/-!
# All capped fixed-row values and uncapped products for one kernel
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem capped_row_le_of_rejections
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length τ))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)) :
    min μ ν ≤ min μ τ := by
  refine le_min (min_le_left _ _) ?_
  by_cases hl : τ < μ
  · exact (min_le_right _ _).trans (pairedRow_le_of_generator hk hp hB hw hv
      (same_pure_hits hu hw he hl (pairedRow_generator hk hp hB hu ht)))
  exact (min_le_left _ _).trans (le_of_not_gt hl)

theorem all_capped_rows_of_rejections
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U) (n : ℕ) :
    SameCappedValue k μ n U W :=
  fun _ _ ht hv => le_antisymm
    (capped_row_le_of_rejections hk hp hB hw hu he.symm hv ht)
    (capped_row_le_of_rejections hk hp hB hu hw he ht hv)

theorem UniversalAnchorKernel.read_below (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t) (hu : U.IsUltrafilterDual)
    (hl : ν < μ) (he : SameCappedValue k μ n U (U.fubini V))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    ReadsRowValue k n ν U V := by
  have hw (j) := (h.base j).ultra
  have ht := he.exact_below hk (hu.fubini V hw) hv hl
  refine ⟨ht,?_⟩
  intro a ha
  have hr (j) : (a j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => rowArray_regular hk (t,n+1)) (hw j)
    exact unique_tcf _ hρ' (ha j) ▸ hρ
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) (fun j => (hp j).trans (lt_finStep_succ _ _))
    V hw ha hu hγ
  exact unique_tcf _ hf ht ▸ hγ

end InfinitaryCombinatorics.PCF
