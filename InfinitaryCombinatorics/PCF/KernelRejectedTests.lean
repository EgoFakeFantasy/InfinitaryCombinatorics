import InfinitaryCombinatorics.PCF.KernelTerminalValue

/-!
# Closure of saturated laws under kernel transitions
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
theorem SaturatedPanelLaw.transition (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hv : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ) :
    SaturatedPanelLaw k μ B Y₀ i τ (U.fubini V) ∧
      RejectedBy (PureQuery μ B) (U.fubini V) = RejectedBy (PureQuery μ B) U := by
  have hc (l) := hv.join l (h.cut (l+1))
  have ht := hv.keep_defect hk hp hB hr htop (h.cut 1) h.defect
  have hle := hv.rejections (h.cut 1)
  have hge := h.extremal _ ⟨hc,ht⟩ hle
  exact ⟨⟨hc,ht,fun W hw hs => (h.extremal W hw (hle.trans hs)).trans hle⟩,
    Subset.antisymm hge hle⟩

theorem same_pure_hits (hu : U.IsUltrafilterDual) (hw : W.IsUltrafilterDual)
    (he : RejectedBy (PureQuery μ B) W = RejectedBy (PureQuery μ B) U)
    (hγ : γ < μ) (hh : U.Eventually fun j => (j,n+1) ∈ B γ) :
    W.Eventually fun j => (j,n+1) ∈ B γ := by
  by_contra hn
  have hq : (n,γ) ∈ RejectedBy (PureQuery μ B) W :=
    (hw.small_iff_not_eventually _).mpr (fun h' => hn ((pure_query_iff hw).mp h').2)
  rw [he] at hq
  exact (hu.small_iff_not_eventually _).mp hq ((pure_query_iff hu).mpr ⟨hγ,hh⟩)

end InfinitaryCombinatorics.PCF
