import InfinitaryCombinatorics.PCF.StationarySiteSchedules

/-!
# Exact uncapped iterated products at site-dependent heights on a persistent floor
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
def SiteValues (k : Point δ → Cardinal.{u}) (M : Point δ → ℕ)
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop :=
  ∀ j, HasTrueCofinality (frame (pairedRow k (fun _ => M j)) (V j)) (length (b j))

theorem SaturatedEmission.values (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (M : Point δ → ℕ) :
    ∃ b, SiteValues k M V b := by
  choose b _ hb using fun j => ultra_tcf_indexed (a := pairedRow k (fun _ => M j))
    (fun t => rowArray_regular hk (t,M j+1)) (h.law j 0).ultra
  exact ⟨b,hb⟩

theorem SaturatedEmission.values_regular (h : SaturatedEmission μ B Y₀ i U V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hb : SiteValues k M V b) (j) : (b j).IsRegular := by
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => M j))
    (fun t => rowArray_regular hk (t,M j+1)) (h.law j 0).ultra
  exact unique_tcf _ hv (hb j) ▸ hν

/-- The row N(j) is chosen at the emitting site, not the receiving one.
Both the scheduled values and their true outer product are preserved. -/
theorem SiteScheduleWitness.floor_product (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hy : FloorPanelStack k μ B R d Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hdm : DominantTrace k μ B E R)
    (hh : ∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m))
    {N₀ : Point δ → ℕ} (hN : ∀ j, d ≤ N₀ j)
    {b' : Point δ → Cardinal.{u}} (hb : SiteValues k N₀ V b)
    (hb' : SiteValues k N₀ (scheduledReturn V J M) b') :
    U.Eventually (fun j => b j = b' j) ∧
      ∀ ρ : Cardinal.{u}, HasTrueCofinality (frame b U) (length ρ) →
        HasTrueCofinality (frame b' U) (length ρ) := by
  have h0 := h.source.enlarge (iInter_subset Y₀ 0)
  have ht := (hdm _ _ _ (h0.enlarge (hy.sub 0)) h.defect).2.1
  have hle (j) : b j < μ := by
    have hx := h.emission.law j 0
    obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun t => rowArray_regular hk (t,0)) hx.ultra
    have hs := ht.2 _ ((hx.enlarge ((hy.sub 0).trans hr)).on_prefix hγ)
    exact ((hy.plateau 0).pure_le_terminal hk hp hB hx hγ (hN j) (hb j)).trans_lt
      (hs.trans_lt h.defect.below)
  have he : U.Eventually (fun j => b j = b' j) :=
    U.eventually_mono (h.emission.site_readings hk hp hB) fun j hj =>
      unique_tcf _ (hj _ (hh j) (M j) (N₀ j) (b j) (hle j) (hb j)) (hb' j)
  refine ⟨he,?_⟩
  intro ρ hρ
  have hreg := h.emission.values_regular hk hb
  obtain ⟨σ,hσ,hσ'⟩ := ultra_tcf_indexed hreg h.source.ultra
  exact tcf_of_eventual_eq hreg ((h.emission.schedule hh M).values_regular hk hb')
    h.source.ultra.1 (unique_tcf _ hσ' hρ ▸ hσ) he hρ

end InfinitaryCombinatorics.PCF
