import InfinitaryCombinatorics.PCF.ReflectedSquareNormal

/-!
# Capture finitely many coded generators on one common stationary subtrace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- Select a new stationary subset for the next code. No
intersection of independently produced stationary sets occurs. -/
theorem ContinuousCut.squareFinite (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hh : ℵ₀ < κ) (hκ : κ = Order.cof (Iio i))
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hlim : Order.IsSuccLimit i) (hT : PcfProject.Stationary T) (N : ℕ) :
    ∃ R ⊆ T, PcfProject.Stationary R ∧ ∀ n < N, ∃ ν ≤ omegaSquareStep (k i),
      ∀ x ∈ R, G (squareCode (k (w x)) n) ⊆ G ν := by
  induction N with
  | zero => exact ⟨T,Subset.rfl,hT,fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
    obtain ⟨R,hR,hs,ha⟩ := ih
    obtain ⟨R',hR',hs',ν,hle,hx⟩ :=
      hw.squareCapture hr hh hκ hu hk hg hc hG hlim hs N
    refine ⟨R',hR'.trans hR,hs',?_⟩
    intro n hn
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl|hlt
    · exact ⟨ν,hle,hx⟩
    obtain ⟨σ,hσ,hm⟩ := ha n hlt
    exact ⟨σ,hσ,fun x ht => hm x (hR' ht)⟩

end InfinitaryCombinatorics.PCF
