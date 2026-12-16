import InfinitaryCombinatorics.PCF.OriginalAddressClosure

/-!
# Recover the reading under the same outer ultrafilter on actual delayed addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
theorem ClubReading.compose {f : Point δ → Cardinal.{u}} (h : ClubReading f)
    (s : Point δ → Point δ) : ClubReading (f ∘ s) :=
  ⟨fun _ => h.regular _,fun _ => h.prog _⟩

theorem ClubReading.recover {f g : Point δ → Cardinal.{u}}
    (h : ClubReading f) (hg : ClubReading g)
    (hu : U.IsUltrafilterDual) (hw : ∀ j, (W j).IsUltrafilterDual)
    (he : U.Eventually fun j => HasTrueCofinality (frame f (W j)) (length (g j)))
    (ht : HasTrueCofinality (frame f (U.fubini W)) (length τ)) :
    HasTrueCofinality (frame g U) (length τ) := by
  obtain ⟨γ,_,hv⟩ := hg.realize hu
  have hx : γ = τ := unique_tcf _ (h.sum hg hu hw he hv) ht
  exact hx ▸ hv

theorem ActualAddressTable.used (t : ActualAddressTable k μ T W s)
    (h : CutRowData k μ G C) (v : LateCutKernel k E T a W)
    (w : CutLaw T i U) (ht : HasTrueCofinality
      (frame (horizontalRow k (n+1)) (U.fubini W)) (length τ)) (hb : τ < μ) :
    U.Eventually fun j => HasTrueCofinality (frame (horizontalRow k (n+1)) (W j))
      (length (finStep (k (s n j)) (n+1))) ∧ finStep (k (s n j)) (n+1) ≤ τ := by
  have hw := h.reading (n+1)
  have hu := inner_le_sum_reading hw.regular hw.prog v.ultra w.ultra ht
  apply U.eventually_mono (U.eventually_and w.sites hu)
  intro j hj
  obtain ⟨γ,_,ht⟩ := hw.realize (v.ultra j)
  have hle := hj.2 _ ht
  rw [t n j hj.1.1 γ (hle.trans_lt hb) ht]
  exact ⟨ht,hle⟩

end InfinitaryCombinatorics.PCF
