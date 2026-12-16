import InfinitaryCombinatorics.PCF.NormalHeightLimit

/-!
# Successor blocks up to the square threshold
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
theorem NormalHeight.finite (hF : NormalHeight F) (n : ℕ) :
    NormalHeight (fun x => finStep (F x) n) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    simpa only [finStep_succ] using ih.succ

theorem NormalHeight.block (hF : NormalHeight F) :
    NormalHeight (fun x => omegaStep (F x)) :=
  NormalHeight.sup (D := fun n x => finStep (F x) n) hF.finite

theorem NormalHeight.blocks (n : ℕ) :
    NormalHeight (fun x : Cardinal.{u} => omegaStep^[n] x) := by
  induction n with
  | zero => exact NormalHeight.base
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using ih.block

theorem NormalHeight.square : NormalHeight (omegaSquareStep.{u}) :=
  NormalHeight.sup (D := fun n x => omegaStep^[n] x) NormalHeight.blocks

end InfinitaryCombinatorics.PCF
