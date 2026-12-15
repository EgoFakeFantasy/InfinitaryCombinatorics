import InfinitaryCombinatorics.PCF.PanelIteration

/-!
# One kernel before the choice of any saturated law or row at a cut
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
/-- One kernel handles every saturated incoming law and every finite
iterate at this cut, including all fixed rows simultaneously. -/
structure StationaryKernelWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  kernel : UniversalAnchorKernel μ B Y₀ i V
  witness : ∃ U τ, StablePanelLaw k μ B Y₀ i τ U
  universal : ∀ U τ, SaturatedPanelLaw k μ B Y₀ i τ U → KernelOrbit k μ B Y₀ i τ U V

theorem ReceiverData.stationary_kernel (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ V, StationaryKernelWitness k μ B Y₀ i V} := by
  obtain ⟨Y₀,hy,hY,hs⟩ := h.stationary_stable_panels hf hm hd hu hk hg hc hw
    hb he hbad hRE hED hR hdm
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  refine ⟨Y₀,hy,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,ht⟩
  obtain ⟨V,hV⟩ := hy.universal_kernel h0 hw h.system (ht.cut 0)
  refine ⟨hi,V,hV,⟨U,τ,ht⟩,?_⟩
  intro W γ hw'
  have htop := (hdm _ _ _ ((hw'.cut 0).enlarge (hy.sub 0)) hw'.defect).2.1
  exact hV.orbit h0 hp h.system ((hy.sub 0).trans hRE) htop hw'

end InfinitaryCombinatorics.PCF
