import Formalizations.UniversalNull.GroveDecision
import Formalizations.UniversalNull.RealReading

/-! Borel continuous-map names at key zero over an arbitrary prefix.
The no-atoms conclusion uses the exact two-copy hypothesis. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

variable (x : ℕ → T)

theorem grove_continuous_name :
    ∃ F : Grove f → C(Bits, Bits), Measurable F ∧
      ∀ᶠ w in residual (Grove f), ∀ z, F w z = keyZero x w.tree z := by
  classical
  obtain ⟨S,g,d,h⟩ := eventually_residual.mp (grove_real_continuous f x)
  let F : Grove f → C(Bits, Bits) := fun w =>
    if hw : w ∈ S then ⟨keyZero x w.tree,(h w hw).comp (continuous_const.prodMk continuous_id)⟩
    else ContinuousMap.const _ (fun _ => false)
  refine ⟨F,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro z
    have eq : (fun w => F w z) =
        S.piecewise (fun w => keyZero x w.tree z) (fun _ _ => false) := by
      funext w
      by_cases hw : w ∈ S <;> simp [F,hw]
      rfl
    rw [eq]
    exact Measurable.piecewise g.measurableSet
      ((forestReal_measurable x).comp (Grove.tree_cont.measurable.prodMk measurable_const)) measurable_const
  filter_upwards [residual_of_dense_Gδ g d] with w hw z
  simp [F,hw]
  rfl


variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


def groveZero (v : Extension (inputs b a Unit) (GroveBA f))
    (F : Grove f → C(Bits, Bits)) (n : ℕ) : Prop :=
  ∃ S, ∃ m, sections (inputs b a Unit) (Grove f) v = event _ S m ∧
    ∀ᶠ w in residual (Grove f), ∀ y : Unit → Input,
      (y ()).1 = 0 → ((w,y) ∈ S ↔ F w (y ()).2 n = true)

theorem grove_sample_name :
    ∃ F : Grove f → C(Bits, Bits), Measurable F ∧
      (∀ n, groveZero f b a (groveJ f hi b a hb ha Unit (tupleSingle f (x n))) F n) ∧
      ∀ c : Columns f f, equalReal x c.left c.right = ⊥ →
        ∀ᶠ w in residual (Grove f), Function.Injective (F w) ∧
          NoAtoms ((bits b).map (F w)) := by
  obtain ⟨F,m,eq⟩ := grove_continuous_name f x
  refine ⟨F,m,?_,?_⟩
  · intro n
    refine ⟨_,_,groveJ_single f hi b a hb ha (x n),?_⟩
    filter_upwards [eq] with w hw y hy
    rw [hw,keyZero,show ((0,(y ()).2) : Input) = y () by rw [← hy],forestReal_bit]
    exact ⟨fun h => h.2 (),fun h => ⟨by simp [oneFibreRow],fun _ => h⟩⟩
  intro c diff
  letI := bits_no_point b a hb ha
  filter_upwards [eq,grove_real_injective f x hi c diff] with w hw inj
  have k : Function.Injective (F w) := by
    intro u v e
    rw [hw,hw] at e
    exact congrArg Prod.snd (inj e)
  exact ⟨k,Transport.atomless_map _ univ (by simp) _ (F w).continuous.measurable k.injOn⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
