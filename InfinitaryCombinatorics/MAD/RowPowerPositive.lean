import InfinitaryCombinatorics.Filters.RowPowerReductions
import InfinitaryCombinatorics.MAD.RowPowerBorel
import InfinitaryCombinatorics.MAD.PositiveExhaustion
import InfinitaryCombinatorics.MAD.CantorDecisions

/-!
# A strict Rudin–Keisler step inside a Katětov–Blass class

The tails of the row partition are positive. A pseudointersection of
them meets every row in a finite set, hence is small in the row power.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set

variable (e : ℕ ≃ ℕ × ℕ) {J K : SetIdeal ℕ}

theorem rowPower_tall_iff (ha : Admissible J) : Tall (rowPower e J) ↔ Tall J := by
  rw [tall_iff_not_kb_fin (rowPower_admissible e ha),tall_iff_not_kb_fin ha]
  exact ⟨fun h k => h ((rowPower_kb e J).trans k),fun h k => h ((rowPower_rb e ha).kb.trans k)⟩

/-- On a positive restriction one row remains positive. Use that row
to pull the convergence problem back to the original ideal. -/
theorem rowPower_hereditaryCantorFinBW_iff :
    HereditaryCantorFinBW (rowPower e J) ↔ HereditaryCantorFinBW J := by
  refine ⟨fun h => h.of_rudinKeisler (rowPower_rk e J),fun h => ?_⟩
  apply hereditaryCantorFinBW_iff_localize.mpr
  intro Q hQ
  obtain ⟨i,hi⟩ := not_forall.mp (mt (rowPower_small e J Q).mpr hQ)
  let f (j : ℕ) := e.symm (i,j)
  apply (hereditaryCantorFinBW_iff_localize.mp h (f ⁻¹' Q) hi).of_katetov
  exact ⟨f,fun s hs => (rowPower_small e J (s ∩ Q)).mp hs i⟩

theorem rowPower_not_pPlus (ha : Admissible J) :
    ¬ PositivePseudointersections (rowPower e J) := by
  let A (n : ℕ) := {x | n ≤ (e x).1}
  have decr : Antitone A := fun _ _ h _ h' => le_trans h h'
  have pos (n) : Positive (rowPower e J) (A n) := by
    intro h
    apply ha.1
    refine J.subset_small ((rowPower_small e J _).mp h n) ?_
    intro j _
    simp [A]
  intro h
  obtain ⟨R,hR,hr⟩ := h A decr pos
  apply hR
  apply (rowPower_small e J R).mpr
  intro i
  have inj : Function.Injective (fun j : ℕ => e.symm (i,j)) :=
    fun _ _ he => (Prod.mk.inj (e.symm.injective he)).2
  apply J.subset_small (ha.finite_small ((hr (i+1)).preimage inj.injOn))
  intro j hj
  exact ⟨hj,by simp [A]⟩

theorem rowPower_not_fsigma (ha : Admissible J) : ¬ FSigma (rowPower e J) :=
  fun h => rowPower_not_pPlus e ha h.positivePseudointersections

/-- No Fσ ideal can have this ideal as its Rudin–Keisler image. -/
theorem rowPower_not_rk (ha : Admissible J) (hk : FSigma K) :
    ¬ RudinKeisler (rowPower e J) K :=
  fun h => rowPower_not_fsigma e ha (h.fsigma hk)

end InfinitaryCombinatorics.SetIdeal
