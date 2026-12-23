import Formalizations.UniversalNull.MassOperators
import Formalizations.UniversalNull.CoupledStep
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Transport of real names along any presentation of a complete Boolean
algebra by measurable events. Doob–Dynkin supplies measurable versions
in either presentation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasureTheory
open scoped NNReal

open Coupled
variable {X W : Type*} [mX : MeasurableSpace X] [CompleteBooleanAlgebra W]
    {L : Filter X} {ρ : BoundedLatticeHom (events L) W} (U : Reading ρ)

def evIso (e : W ≃o events L) := (stoneTruth W).symm.trans e

theorem Reading.transport (e : W ≃o events L) (inv : ∀ a, ρ (e a) = a)
    (V : Reading (truthInv W)) {f : Point W → ℝ≥0∞} {g : X → ℝ≥0∞}
    (agree : ∀ D, MeasurableSet D → Matches (evIso e) (f ⁻¹' D) (g ⁻¹' D)) :
    V.value f = U.value g := by
  funext y
  refine tendsto_nhds_unique ?_ (U.cv g y)
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨t,sub,op,hy⟩ := mem_nhds_iff.mp hs
  have m := agree t op.measurableSet
  have eq : ρ (event L _ m.mr) = truthInv W (event _ _ m.ml) := by
    rw [← m.eq]
    exact inv _
  have yes : f ⁻¹' t ∈ V.filters y := (V.cv f y) (op.mem_nhds hy)
  have mem : g ⁻¹' t ∈ U.filters y := (U.test _ _ m.mr).mpr
    (eq.symm ▸ (V.test _ _ m.ml).mp yes)
  exact mem_of_superset mem (preimage_mono sub)

variable [CountableInterFilter L] (e : W ≃o events L) (inv : ∀ a, ρ (e a) = a)

include inv in
theorem Reading.lift_cont {f : Point W → ℝ≥0∞} (cf : Continuous f)
    {b : ℝ≥0∞} (bd : ∀ y, f y ≤ b) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧ (∀ x, g x ≤ b) ∧ U.value g = f := by
  obtain ⟨V⟩ := reading_exists (truthInv W)
  let j := evIso e
  have h : Measurable[(space (e := j)).comap left] f := by
    rw [left_induces]
    exact cf.measurable
  obtain ⟨F,m,eq⟩ := h.exists_eq_measurable_comp
  let H := fun z => min (F z) b
  have mh : Measurable H := m.min measurable_const
  have hl : f = H ∘ left := funext fun y => by
    have a : f y = F (left y) := congrFun eq y
    change f y = min (F (left y)) b
    rw [← a,min_eq_left (bd y)]
  refine ⟨H ∘ right,mh.comp (right_meas j),fun _ => min_le_right _ _,?_⟩
  rw [← V.represent cf (EventuallyEq.rfl : f =ᶠ[residual _] f)]
  symm
  apply U.transport e inv V
  rw [hl]
  exact fun D mD => mh mD

include inv in
theorem Reading.reflect {f g : X → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (eq : U.value f = U.value g) : f =ᶠ[L] g := by
  obtain ⟨V⟩ := reading_exists (truthInv W)
  let j := evIso e
  have h {v : X → ℝ≥0∞} (mv : Measurable v) :
      ∃ F : Coupled j → ℝ≥0∞, Measurable F ∧ v = F ∘ right := by
    have r : Measurable[(space (e := j)).comap right] v := by
      rw [right_induces]
      exact mv
    exact r.exists_eq_measurable_comp
  obtain ⟨F,mF,rfl⟩ := h mf
  obtain ⟨G,mG,rfl⟩ := h mg
  have eqF := U.transport e inv V (f := F ∘ left) (g := F ∘ right) (fun _ m => mF m)
  have eqG := U.transport e inv V (f := G ∘ left) (g := G ∘ right) (fun _ m => mG m)
  have left_eq : F ∘ left =ᶠ[residual (Point W)] G ∘ left := by
    have l := V.realize (f := F ∘ left) ⟨_,mF.comp (left_meas j),EventuallyEq.rfl⟩
    have r := V.realize (f := G ∘ left) ⟨_,mG.comp (left_meas j),EventuallyEq.rfl⟩
    rw [eqF,eq,← eqG] at l
    exact l.symm.trans r
  exact (same j (measurableSet_eq_fun mF mG)).mp left_eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
