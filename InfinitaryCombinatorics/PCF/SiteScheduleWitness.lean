import InfinitaryCombinatorics.PCF.DependentRowPreservation

/-!
# Stationary schedule data with a genuine common source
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
/-- The source is concentrated on the actual intersection and the
admissible kernel class is nonempty. -/
structure SiteScheduleWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  source : CutLaw (⋂ l, Y₀ l) i U
  defect : TerminalDefect k μ U τ
  kernel : ∃ Z, UniversalAnchorKernel μ B Y₀ i Z
  emission : SaturatedEmission μ B Y₀ i U V
  returned : ∀ J : Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) → ∀ M,
      TerminalDefect k μ (U.fubini (scheduledReturn V J M)) τ

theorem PanelStack.site_schedule (h : PanelStack k μ B R Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ)
    (hT : T ⊆ ⋂ l, Y₀ l) (hV : TerminalPanel k μ B T i U V b) :
    ∃ Z, SiteScheduleWitness k μ B Y₀ i τ U Z := by
  have hu := hU.enlarge hT
  have h0 := hu.enlarge (iInter_subset _ 0)
  have hh : TerminalPanel k μ B (⋂ l, Y₀ l) i U V b := by
    refine ⟨fun j => (hV.law j).enlarge hT,hV.value,?_⟩
    apply U.eventually_mono hV.anchored
    rintro j ⟨X,hX,hx⟩
    exact ⟨X,hX.trans hT,hx⟩
  obtain ⟨Z,hz⟩ := hh.saturated_emission hk hw hB
  have htop := (hdm _ _ _ (h0.enlarge (h.sub 0)) ht).2.1
  exact ⟨Z,hu,ht,h.universal_kernel hk hw hB h0,hz,fun _ hj =>
    hz.return_law hk hp hB ((h.sub 0).trans hr) htop hu.ultra ht hj⟩

end InfinitaryCombinatorics.PCF
