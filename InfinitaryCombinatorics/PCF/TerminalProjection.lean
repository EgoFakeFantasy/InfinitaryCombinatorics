import InfinitaryCombinatorics.PCF.PanelBranch

/-!
# Push the very same law along named upper coordinates

A single map serves all finite block thresholds. The original
true cofinality survives pushforward, not just the upper bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem ExactPanel.push (h : ExactPanel k μ B R i U τ V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (he : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length τ) := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hr hu
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  exact (readout_tcf_iff g hr (fun t => (hp t).trans (base_lt_horizontalRow k 0 t)) hu τ).mpr
    (tcf_of_eventual_eq (h.regular hk) (fun j => hr (g j)) hu.1 hτ
      (U.eventually_mono he fun _ hj => hj.1) h.profile_value)

theorem ExactPanel.moves (h : ExactPanel k μ B R i U τ V b)
    (he : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) (m : ℕ) :
    U.Eventually fun j => omegaStep^[m] (k i) < k (g j) := by
  apply U.eventually_mono (U.eventually_and he (h.exits (m+2)))
  intro j hj
  have hgt := (hj.2.strict (h.value j)).trans_eq hj.1.1
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at hgt
  have hm := Order.lt_succ_iff.mp
    (show omegaStep (omegaStep (omegaStep^[m] (k i))) < Order.succ (omegaStep (k (g j)))
      from hgt)
  exact lt_of_not_ge fun hle => (lt_omegaStep _).not_ge (hm.trans (omegaStep_monotone hle))

theorem ExactPanel.constant_rows (h : ExactPanel k μ B R i U τ V b)
    (he : U.Eventually fun j => b j = τ) (m : ℕ) :
    U.Eventually fun j =>
      HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) ∧
        BlockRowsBelow k i τ m (V j) :=
  U.eventually_mono (U.eventually_and he (h.exits m))
    fun j hj => ⟨hj.1 ▸ h.value j,hj.2⟩

end InfinitaryCombinatorics.PCF
