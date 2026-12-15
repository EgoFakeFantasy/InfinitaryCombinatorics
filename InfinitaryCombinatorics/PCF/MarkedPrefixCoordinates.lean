import InfinitaryCombinatorics.PCF.DominantCutLabels

/-!
# A second generator system which tests all first-pass defect labels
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
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
def TestsDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∀ i W ν, CutLaw R i W → TerminalDefect k μ W ν →
    ∀ γ, OnSupport (rowArray k) (G γ) ν → G ν ⊆ G γ

theorem DominantTrace.marked_system (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ G, JechSystem (rowArray k) G ∧ TestsDefects k μ G R := by
  obtain ⟨b,hb,hl⟩ := h.label_list hk hp
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  obtain ⟨G,hG,ht⟩ := jech_tests_small (rowArray_regular hk)
    (rowArray_progressive hk hp) hp' hb
  refine ⟨G,hG,?_⟩
  intro j W ν hw hd γ
  rw [← hl j W ν hw hd]
  exact ht γ j

/-- At an actual terminal coordinate no selection of inner labels is needed. -/
theorem JechSystem.tests_terminal (hG : JechSystem (rowArray k) G)
    (hl : τ ∈ range (horizontalRow k 0)) (γ)
    (hon : OnSupport (rowArray k) (G γ) τ) : G τ ⊆ G γ := by
  obtain ⟨j,rfl⟩ := hl
  exact hG.transitive γ (j,0) ((hG.closed γ).subset hon)

end InfinitaryCombinatorics.PCF
