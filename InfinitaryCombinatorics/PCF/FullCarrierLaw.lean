import InfinitaryCombinatorics.PCF.RawCarrierLimit

/-!
# Unchanged laws and all mixed height selectors on the common carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
structure FullCarrierLaw (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (z : Point δ → ℕ) (P : Finset Cardinal.{u}) (j : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop where
  cut : CutLaw Y j U
  terminal : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  select : ∀ v : Point δ → ℕ, (∀ l ∈ Y, v l = 0 ∨ z l < v l) →
    ∃ ν, ν.IsRegular ∧ horizontalRow k 0 j < ν ∧ ν ≤ τ ∧ ν ∉ P ∧
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) l) U) (length ν)

theorem RawRowCarrier.full (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ)
    (hU : CutLaw Y j U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    FullCarrierLaw k Y z P j τ U := by
  refine ⟨hU,ht,fun v hg => ?_⟩
  have hs : CarrierLaw Y z j U (fun l => (l,v l)) :=
    ⟨hU.stripe (fun l _ => Nat.eq_zero_or_pos (v l)),
      U.eventually_mono hU.sites fun l hl => hg l hl.1⟩
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed
    (a := fun l => horizontalRow k (v l) l) (fun l => rowArray_regular h.aleph (l,v l)) hU.ultra
  have hI := PeakReadings.point_size h.aleph h.size
  have hz := p.marginal h hI hs ht hv
  exact ⟨ν,hν,p.above h hI hs hU.strict_limit hp hv,hz.1,hz.2,hv⟩

end InfinitaryCombinatorics.PCF
