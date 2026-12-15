import InfinitaryCombinatorics.PCF.SiteScheduleWitness

/-!
# Stationary many true source laws admitting arbitrary site schedules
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
theorem ReceiverData.stationary_schedules (h : ReceiverData k μ C D B P r f)
    (hf : FiniteRowClub k μ) (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hb : ∀ j, k j < μ) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hbad : ¬ OmegaOneClub k μ) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, PanelStack k μ B R Y₀ ∧ IsClub (⋂ l, Y₀ l) ∧
      PcfProject.Stationary {i ∈ (⋂ l, Y₀ l) | ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V} := by
  obtain ⟨Y,hy,hY⟩ := h.panel_stack hd hu hk hg hc hw hR (hRE.trans hED)
  have hsub := (iInter_subset Y 0).trans (hy.sub 0)
  obtain ⟨T,hT,ht,hr⟩ := h.reflect_subclub hd hu hk hg hc hw hY (hsub.trans (hRE.trans hED))
  obtain ⟨Q,hQ,_,_,hs⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad ht
  refine ⟨Y,hy,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hit := strictLimitPoints_subset_of_dirSupClosed ht.dirSupClosed
    (strictLimitPoints_mono hQ hi)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hu' := hU.enlarge (hX.trans hQ)
  obtain ⟨V,b,hv⟩ := hr.panel h0 hit hT hu'
  obtain ⟨Z,hz⟩ := hy.site_schedule h0 hp hw h.system hRE hdm (hu'.enlarge hT)
    (τ := τ) ⟨hlo,hn,hτ⟩ Subset.rfl hv
  exact ⟨hT hit,U,τ,Z,hz⟩

end InfinitaryCombinatorics.PCF
