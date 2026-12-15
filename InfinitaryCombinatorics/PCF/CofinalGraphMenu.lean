import InfinitaryCombinatorics.PCF.EscapeMenu

/-!
# A stationary family of full receiving-site graph menus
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
theorem PersistentFloor.graph_menus (h : PersistentFloor k μ B R d₀)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) (hdm : DominantTrace k μ B E R) :
    ∃ Y₀, FloorPanelStack k μ B R d₀ Y₀ ∧ PcfProject.Stationary {i ∈ R |
      ∃ U τ V, SiteScheduleWitness k μ B Y₀ i τ U V ∧
        ∀ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) → ∀ d ≥ d₀,
          ScreenGraphMenu k μ B Y₀ i U V τ F d} := by
  obtain ⟨Y,hY,hs⟩ := h.schedules hr hd hu hk hg hc hw hRE hED hR hdm
  refine ⟨Y,hY,stationary_mono ?_ hs⟩
  rintro i ⟨hi,U,τ,V,hv⟩
  exact ⟨hi,U,τ,V,hv,fun _ hf _ hm => hv.menu (hY.plateau 0)
    (fun j => (hu.trans (hk j)).le) (fun j => (mk_ord_toType δ).trans_lt (hk j))
    hw hr.system hf hm⟩

end InfinitaryCombinatorics.PCF
