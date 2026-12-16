import InfinitaryCombinatorics.PCF.ScheduleSupply

/-!
# Two-sided bounds on every local fixed-row score
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

theorem ScheduledLift.high (t : ScheduledLift k V H F B e' D z s) (y : Y) :
    CutLaw E (e' y).site (e' y).law ∧ Order.cof (Iio (e' y).site) = ℵ₀ ∧
    omegaStep (omegaStep (k (e' y).site)) < s 0 y ∧
    ∀ m ≥ a, finStep (omegaStep (k (e' y).site)) (m+1) ≤ s (m+1) y ∧ s (m+1) y ≤ s 0 y := by
  obtain ⟨hc,ho,τ,hτ⟩ := (e' y).valid
  have hz : τ = s 0 y := unique_tcf (horizontalRow k 0) hτ.1 ((t.fixed 0).inner y)
  subst τ
  refine ⟨hc,ho,hτ.2.1,?_⟩
  intro m hm
  obtain ⟨θ,hθ,hv,hle⟩ := hτ.2.2 m hm
  have ht : θ = s (m+1) y := unique_tcf _ hv ((t.fixed (m+1)).inner y)
  exact ht ▸ And.intro hle hθ

end InfinitaryCombinatorics.PCF
