import InfinitaryCombinatorics.PCF.PureRowTest

/-!
# One fixed extremal defect law for a countable stack of traces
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
def RowLimitLaws (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) :
    Set (Ideal (Point δ)) :=
  {U | (∀ l, CutLaw (Y₀ l) i U) ∧ TerminalDefect k μ U τ}

/-- A law on each trace level, not necessarily on their intersection. -/
structure SaturatedPanelLaw (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (U : Ideal (Point δ)) : Prop where
  cut : ∀ l, CutLaw (Y₀ l) i U
  defect : TerminalDefect k μ U τ
  extremal : ∀ W ∈ RowLimitLaws k μ Y₀ i τ,
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W →
      RejectedBy (PureQuery μ B) W ⊆ RejectedBy (PureQuery μ B) U

theorem exists_saturated_panel_law (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hne : (RowLimitLaws k μ Y₀ i τ).Nonempty) :
    ∃ U, SaturatedPanelLaw k μ B Y₀ i τ U := by
  have hu : ∀ W ∈ RowLimitLaws k μ Y₀ i τ, W.IsUltrafilterDual :=
    fun _ hW => (hW.1 0).ultra
  have hc : ∀ W, LawCluster (RowLimitLaws k μ Y₀ i τ) W → W ∈ RowLimitLaws k μ Y₀ i τ := by
    intro W hw
    exact ⟨fun l => hw.cut (fun _ hz => hz.1 l),
      hw.defect hk hp hB (fun _ hz => ⟨(hz.1 0).ultra,hz.2⟩)⟩
  obtain ⟨W,hw,hW⟩ := exists_maximal_rejection (PureQuery μ B) hne hu hc
  exact ⟨W,hw.1,hw.2,hW⟩

end InfinitaryCombinatorics.PCF
