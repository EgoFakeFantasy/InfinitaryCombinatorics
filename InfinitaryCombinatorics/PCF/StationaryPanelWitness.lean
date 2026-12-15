import InfinitaryCombinatorics.PCF.StablePanelLaw

/-!
# Stationarily many actual pure-row saturation witnesses in the dominant case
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
/-- Saturation is simultaneous over fixed tests. It is not a joint
stage for all heights. The chosen law belongs to every level, which
need not mean that it concentrates on their countable intersection. -/
theorem ReceiverData.stationary_stable_panels (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ U τ, StablePanelLaw k μ B Y₀ i τ U} := by
  obtain ⟨Y₀,hy,hY⟩ := h.panel_stack hd hu hk hg hc hw hR (hRE.trans hED)
  obtain ⟨Q,hQ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hY
  refine ⟨Y₀,hy,hY,stationary_mono ?_ hst⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hQ)
  have hdef : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  obtain ⟨W,hW⟩ := hy.stable hu hk hg hc hw h.system hRE hdm hcut hdef
  exact ⟨strictLimitPoints_subset_of_dirSupClosed hY.dirSupClosed
    (strictLimitPoints_mono hQ hi),W,τ,hW⟩

end InfinitaryCombinatorics.PCF
