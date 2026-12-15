import InfinitaryCombinatorics.PCF.CleanAddressValue

/-!
# One outer large set of inner laws works for every free height law on the band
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
def CommonCleanTrace (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u}) (Z : Set ℕ)
    (W : Ideal (Point δ)) (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  SurvivesBand k B R i τ F a ∧
  HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
  SpectralTrace a (heightFr Z) τ τ ∧
  ∀ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual → (heightFr Z).Le L →
    SameInnerOrder k τ W L a

theorem ExactPanel.clean_orders (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hc : PurifiedBand k B R i τ F Z) :
    U.Eventually fun j => CommonCleanTrace k B R i τ F Z (V j) (s j) := by
  have he := h.survives hs hk hp hw hB hu ht hc.finite hc.small
  have hV (j) := (h.law j).ultra
  obtain ⟨W,hW,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc.cofinal)
  have hw' := freeHeights_of_extends hW hl
  obtain ⟨c,hc'⟩ := h.exchange hs hk hp hw hB hu ht (J := fun _ => W) (fun _ => hw')
  apply U.eventually_mono (U.eventually_and he hc'.bound)
  rintro j ⟨hj,hj'⟩
  have ht' := hj.value hs hV hk hp hB hc
  have hval (L : Ideal (ULift.{u} ℕ)) (hL : L.IsUltrafilterDual) (hle : (heightFr Z).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (hs.regular hk hV j) hL
    obtain ⟨h1,h2⟩ := ht'.1 L hL hle ν hv
    exact (le_antisymm h2 h1) ▸ hv
  have hτ : b j = τ := le_antisymm (h.cap j)
    ((unique_tcf _ (hval W hW hl) (hc'.pure j)).le.trans hj')
  have hb : HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) := hτ ▸ h.value j
  refine ⟨hj,hb,ht',?_⟩
  intro L hL hle
  have hL' := freeHeights_of_extends hL hle
  exact ⟨hb,hval L hL hle,hL'.sites hk hp hw hB (hV j) hb,
    hs.heights hk hp (hV j) hL' (hval L hL hle)⟩

end InfinitaryCombinatorics.PCF
