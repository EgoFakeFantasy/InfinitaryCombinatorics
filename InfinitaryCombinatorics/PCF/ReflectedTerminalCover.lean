import InfinitaryCombinatorics.PCF.ReflectedRowClub

/-!
# Terminal reflection and a uniform missing tail at one fixed anchor

All eventual finite heights of the anchor are handled by
the same cut law. For a missing terminal address, first fix
the anchor and only then choose its height threshold.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.terminal (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hl : γ < μ) (he : U.Eventually fun t => (t,0) ∈ B γ) :
    (j,0) ∈ B γ := by
  rw [← hB.closed γ]
  apply omegaStep_support (hk j) (rowArray_regular hk) (hw j) (r := fun n => (j,n+1))
    (fun _ => rfl)
  intro n
  refine ⟨max d n,le_max_right _ _,h _ γ hl ?_⟩
  exact U.eventually_mono (U.eventually_and hu.sites he) fun t ht =>
    hB.transitive _ (t,0) ht.2 (hC.tail t ht.1.1 _ (le_max_left _ _))

theorem missing_pure_tail (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hn : (j,0) ∉ B γ) :
    ∃ a, ∀ n ≥ a, (j,n+1) ∉ B γ := by
  by_contra! h
  apply hn
  rw [← hB.closed γ]
  exact omegaStep_support (hk j) (rowArray_regular hk) (hw j)
    (r := fun n => (j,n+1)) (fun _ => rfl) h

end InfinitaryCombinatorics.PCF
