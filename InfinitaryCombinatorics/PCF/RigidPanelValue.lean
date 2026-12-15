import InfinitaryCombinatorics.PCF.ProfileSaturation

/-!
# Read each fixed low pure row at the same law across all deep panels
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
/-- Output and input are identical below μ; values above the cutoff
are not identified. The whole assertion is uniform over the competing
panels at a given level. -/
def SameCappedValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (n : ℕ)
    (U W : Ideal (Point δ)) : Prop :=
  ∀ ρ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ρ) →
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) →
    min μ ρ = min μ γ

theorem TerminalPanel.pure_lower_cap (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hw : HasTrueCofinality (frame (pairedRow k (fun _ => n)) (U.fubini V)) (length γ)) :
    min μ ν ≤ min μ γ := by
  refine le_min (min_le_left _ _) ?_
  by_cases hl : γ < μ
  · have he : (U.fubini V).Eventually (PureQuery μ B (n,γ)) :=
      (pure_query_iff (h.join hu).ultra).mpr
        ⟨hl,pairedRow_generator hk hp hB (h.join hu).ultra hw⟩
    exact (min_le_right _ _).trans (pairedRow_le_of_generator hk hp hB hu hv
      ((pure_query_iff hu).mp (h.pure_reflect he)).2)
  exact (min_le_left _ _).trans (le_of_not_gt hl)

theorem SaturatedPanelLaw.row_recovery (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hy : Antitone Y₀) (n : ℕ) :
    ∃ d, ∀ l ≥ d, ∀ V b, ExactPanel k μ B (Y₀ l) i U τ V b →
      SameCappedValue k μ n U (U.fubini V) := by
  have hu := (h.cut 0).ultra
  obtain ⟨ρ,_,hr⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun x => rowArray_regular hk (x,n+1)) hu
  by_cases hρ : ρ < μ
  · have he : U.Eventually (PureQuery μ B (n,ρ)) :=
      (pure_query_iff hu).mpr ⟨hρ,pairedRow_generator hk hp hB hu hr⟩
    obtain ⟨d,hd⟩ := h.recovery hk hp hB hy he
    refine ⟨d,?_⟩
    intro l hl V b hx ρ' γ hr' hγ
    have hj := hx.join hu
    have hv := hd l hl _ hj ⟨h.defect.below,h.defect.missing,hx.joint_value⟩
      (hx.test_inclusion hu)
    have hle := pairedRow_le_of_generator hk hp hB hj.ultra hγ
      ((pure_query_iff hj.ultra).mp hv).2
    exact le_antisymm (hx.pure_lower_cap hk hp hB hu hr' hγ)
      (min_le_min_left μ (hle.trans_eq (unique_tcf _ hr hr')))
  refine ⟨0,?_⟩
  intro l _ V b hx ρ' γ hr' hγ
  have hle : μ ≤ ρ' := (le_of_not_gt hρ).trans_eq (unique_tcf _ hr hr')
  exact le_antisymm (hx.pure_lower_cap hk hp hB hu hr' hγ)
    (le_min (min_le_left _ _) ((min_le_left _ _).trans hle))

end InfinitaryCombinatorics.PCF
