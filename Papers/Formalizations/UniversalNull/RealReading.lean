import Formalizations.UniversalNull.ForestReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Formalizations.UniversalNull.SingleRow

/-! A Borel name in the compact-open space of continuous Cantor maps.
On key zero it reads the image of every bit of the given Boolean name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable {T : Type u} [CompleteBooleanAlgebra T] (x : ℕ → T)

theorem continuous_name :
    ∃ F : World (Point T) → C(Bits, Bits), Measurable F ∧
      ∀ᶠ w in residual (World (Point T)), ∀ z, F w z = keyZero x w z := by
  classical
  obtain ⟨S,g,d,h⟩ := eventually_residual.mp (forestReal_continuous x)
  let F : World (Point T) → C(Bits, Bits) := fun w =>
    if hw : w ∈ S then ⟨keyZero x w,(h w hw).comp (continuous_const.prodMk continuous_id)⟩
    else ContinuousMap.const _ (fun _ => false)
  refine ⟨F,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro z
    have eq : (fun w => F w z) =
        S.piecewise (fun w => keyZero x w z) (fun _ _ => false) := by
      funext w
      by_cases hw : w ∈ S <;> simp [F,hw]
      rfl
    rw [eq]
    exact Measurable.piecewise g.measurableSet
      ((forestReal_measurable x).comp (measurable_id.prodMk measurable_const)) measurable_const
  filter_upwards [residual_of_dense_Gδ g d] with w hw z
  simp [F,hw]
  rfl

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable [Nonempty (Point T)] {e : ForestBA (Point T) ≃o events (residual (World (Point T)))}
    {α : Dynamics (ForestBA (Point T))}
    {j : CompleteLatticeHom (RowBA (Point T) Unit)
      (Extension (inputs b a Unit) (ForestBA (Point T)))}

def onZero (v : Full b a (Point T) Unit) (F : World (Point T) → C(Bits, Bits)) (n : ℕ) : Prop :=
  ∃ S, ∃ m, v = event _ S m ∧
    ∀ᶠ w in residual (World (Point T)), ∀ y : Unit → Input,
      (y ()).1 = 0 → ((w,y) ∈ S ↔ F w (y ()).2 n = true)

include hb ha in
theorem sample_name (s : Sampling b a hb ha e α j) :
    ∃ F : World (Point T) → C(Bits, Bits), Measurable F ∧
      (∀ n, onZero b a (onSpace e (inputs b a Unit) (j (singleRow T (x n)))) F n) ∧
      (splitsReal x → ∀ᶠ w in residual (World (Point T)),
        Function.Injective (F w) ∧ NoAtoms ((bits b).map (F w))) := by
  obtain ⟨F,m,eq⟩ := continuous_name x
  refine ⟨F,m,?_,?_⟩
  · intro n
    refine ⟨_,measurable_reads (fun _ : Unit => stoneIso T (x n)),single_sample T b a hb ha s _,?_⟩
    filter_upwards [eq] with w hw y hy
    rw [hw,keyZero,show ((0,(y ()).2) : Input) = y () by rw [← hy],forestReal_bit]
    exact ⟨fun h => h (),fun h _ => h⟩
  intro hx
  filter_upwards [eq,forestReal_injective x hx,keyZero_atomless x b a hb ha hx] with w hw inj ha
  rw [show ⇑(F w) = keyZero x w from funext hw]
  exact ⟨fun _ _ h => congrArg Prod.snd (inj h),ha.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
