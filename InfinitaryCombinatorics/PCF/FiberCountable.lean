import InfinitaryCombinatorics.PCF.ActiveAddress

/-!
# Countably many tests on a fiber ideal use a single club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

theorem cutFiberIdeal.list (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (R : ℕ → CutFiber P → Prop)
    (hr : ∀ n, (cutFiberIdeal P hd hu).Eventually (R n)) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ x ∈ fiberRegion P D, ∀ n, R n x := by
  have hs (n : ℕ) : ∃ D, IsClub D ∧ ∀ x ∈ fiberRegion P D, ¬¬ R n x := hr n
  choose D hD hR using hs
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine ⟨_,IsClub.iInter (hco.trans_ne hu.ne') hω hD,fun x hx n => ?_⟩
  exact not_not.mp (hR n x (fiberRegion.mono (iInter_subset D n) hx))

end InfinitaryCombinatorics.PCF
