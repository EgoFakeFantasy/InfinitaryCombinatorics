import InfinitaryCombinatorics.PCF.LowCutScreens

/-!
# A genuinely diverging common ceiling
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- On a Fréchet ladder, countably many eventual tests hold in a
single lower band. The cap is chosen before every later extension
ideal and every (possibly nonmonotone) height selector. -/
theorem ladder_screen_ceiling (he : Function.Injective e)
    {P : ℕ → Point δ → Prop} (hp : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P r)) :
    ∃ H, HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) H ∧
      ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ∀ r ≤ H j, P r j := by
  classical
  choose d hd using fun r => ladder_test_tail (hp r)
  let D (n : ℕ) := (Finset.range (n+1)).sup d
  let g (m : ℕ) := Nat.findGreatest (fun n => D n ≤ m) m
  let H := g ∘ Function.invFun e
  have hH (m) : H (e m) = g m := by simp only [H,Function.comp,Function.leftInverse_invFun he m]
  refine ⟨H,fun n => slope_tail ⟨max (n+1) (D (n+1)),?_⟩,slope_tail ⟨D 0,?_⟩⟩
  · intro m hm
    rw [hH]
    exact Nat.le_findGreatest (le_of_max_le_left hm) (le_of_max_le_right hm)
  intro m hm r hr
  rw [hH] at hr
  have hh : D (g m) ≤ m := Nat.findGreatest_spec (P := fun n => D n ≤ m) (Nat.zero_le m) hm
  exact hd r m ((Finset.le_sup (f := d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans hh)

end InfinitaryCombinatorics.PCF
