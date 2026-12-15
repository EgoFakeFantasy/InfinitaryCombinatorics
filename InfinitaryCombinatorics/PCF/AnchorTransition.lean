import InfinitaryCombinatorics.PCF.SaturatedSiteLaw

/-!
# A return under any universal kernel preserves the emitting site's maximal profile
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
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
theorem SaturatedSiteLaw.step (h : SaturatedSiteLaw μ B Y₀ i j W)
    (hv : UniversalAnchorKernel μ B Y₀ i V) :
    SaturatedSiteLaw μ B Y₀ i j (W.fubini V) ∧
      RejectedBy (SiteQuery μ B) (W.fubini V) = RejectedBy (SiteQuery μ B) W := by
  have hu := (h.legal 1).cut
  have ha : W.fubini V ∈ AnchorLawSpace μ B Y₀ i j :=
    fun l => ⟨hv.join l (h.legal (l+1)).cut,fun n γ hγ he =>
      (h.legal l).reflect n γ hγ (hv.reflect hu hγ he)⟩
  have hs : RejectedBy (SiteQuery μ B) W ⊆ RejectedBy (SiteQuery μ B) (W.fubini V) := by
    intro p hp'
    exact ((ha 0).cut.ultra.small_iff_not_eventually _).mpr fun he =>
      (hu.ultra.small_iff_not_eventually _).mp hp' (hv.reflect hu p.2.property (n := p.1) he)
  have hr := h.maximal _ ha hs
  exact ⟨⟨ha,fun L hl hL => (h.maximal L hl (hs.trans hL)).trans hs⟩,
    Subset.antisymm hr hs⟩

end InfinitaryCombinatorics.PCF
