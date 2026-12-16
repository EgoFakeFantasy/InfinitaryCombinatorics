import InfinitaryCombinatorics.PCF.SlopeGraph

/-!
# Both orientations use the actual station and height grid
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

def SlopeSite (e : ℕ → Point δ) (a : ℕ) (r : Point δ → ℕ → Point δ × ℕ) : Prop :=
  ∀ x y, r (e x) y = (e x,a+y+1) ∨ r (e x) y = (e y,a+x+1)

theorem SlopeSite.fast : SlopeSite e a (fastHeights a) :=
  fun _ _ => Or.inl rfl

theorem SlopeSite.slow (hi : Function.Injective e) : SlopeSite e a (fastStations e a) :=
  fun x _ => Or.inr (by rw [fastStations,Function.leftInverse_invFun hi x])

theorem SlopeSite.thin (hs : SlopeSite e a r) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∀ n, r j n ∈ range e ×ˢ (univ : Set ℕ) := by
  apply (Ideal.finiteSet ℕ).eventually_of_forall
  intro x n
  rcases hs x n with h|h <;> rw [h] <;> exact ⟨mem_range_self _,mem_univ _⟩

/-- The inverse-index threshold forces escape in both coordinates. -/
theorem SlopeSite.rectangle {g : Point δ → ℕ} (hs : SlopeSite e a r)
    (hi : Function.Injective e) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hg : U.Eventually fun j => Function.invFun e j ≤ g j) :
    (gapRectangle e a univ univ).Le (heightLaw U r g) := by
  rintro T ⟨b,hb⟩
  have hj : U.Eventually fun j => e (Function.invFun e j) = j ∧ b ≤ Function.invFun e j := by
    apply he
    exact slope_tail ⟨b,fun x hx => by rw [Function.leftInverse_invFun hi x]; exact ⟨rfl,hx⟩⟩
  have hn : U.Eventually fun j => ¬ T (r j (g j)) := by
    apply U.eventually_mono (U.eventually_and hj hg)
    rintro j ⟨⟨hj,hx⟩,hy⟩
    have hz := hs (Function.invFun e j) (g j)
    rw [hj] at hz
    rcases hz with hz|hz
    · rw [hz]
      simpa only [hj] using hb _ (mem_univ _) hx _ (mem_univ _) (hx.trans hy)
    rw [hz]
    exact hb _ (mem_univ _) (hx.trans hy) _ (mem_univ _) hx
  exact U.subset_small hn fun _ hx hh => hh hx

end InfinitaryCombinatorics.PCF
