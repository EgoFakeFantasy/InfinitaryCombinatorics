import Formalizations.UniversalNull.GroveMeasure
import Formalizations.UniversalNull.GroveReadings

/-! Two formulas for one finite observation, before and after pulling
the table back to a pair over the same root. -/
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
variable (hi : Function.Injective f)

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

variable {I J : Type} [Fintype I] [Fintype J]

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

open MassOp
variable (d : I ↪ F) (p : FibreRow R T I) (q : FibreRow R T J)

theorem arranged_mass (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root)
    (H : Set (J → Input)) :
    rowMeasure f (p.concat q) ((pinLaw b (c ∘ d)).prod (inputs b a J)) (univ ×ˢ H)
      (pinTuple I J s.d) (arranged f s x z e) =
    inputs b a J {y | y ∈ H ∧ p.holds f (FibrePoint.pick f d z) ∧
      x.root q.root ∧ reads x.tree y q.slot} := by
  let W := {y | y ∈ H ∧ p.holds f (FibrePoint.pick f d z) ∧
    x.root q.root ∧ reads x.tree y q.slot}
  have eq : (pinLaw b (c ∘ d)).prod (inputs b a J) (univ ×ˢ W) = inputs b a J W := by
    rw [Measure.prod_prod,measure_univ,one_mul]
  refine Eq.trans (measure_congr ?_) eq
  apply eventuallyEqSet_iff.mpr
  filter_upwards [pin_ae b a (c ∘ d)] with y hy
  change ((y.1 ∈ univ ∧ y.2 ∈ H) ∧ x.root (p.root ⊓ q.root) ∧
    reads (s.w x.tree z.slot) (pinTuple I J s.d y) (p.concat q).slot) ↔
    (y.1 ∈ univ ∧ y.2 ∈ H ∧ (z.root p.root ∧ ∀ i, z.slot (d i) ∈ (p.slot i).val) ∧
      x.root q.root ∧ reads x.tree y.2 q.slot)
  have h : reads (s.w x.tree z.slot) (pinTuple I J s.d y) (p.concat q).slot ↔
      (∀ i, z.slot (d i) ∈ (p.slot i).val) ∧ reads x.tree y.2 q.slot := by
    constructor
    · intro a
      exact ⟨fun i => (s.pin_read _ _ (d i) _ (hy i (mem_univ _)) _).mp (a (.inl i)),
        fun j => (s.rest_read _ _ _ _).mp (a (.inr j))⟩
    rintro ⟨a,b⟩ (i|j)
    · exact (s.pin_read _ _ (d i) _ (hy i (mem_univ _)) _).mpr (a i)
    exact (s.rest_read _ _ _ _).mpr (b j)
  rw [h,InfHomClass.map_inf,← e]
  simp only [inf_Prop_eq]
  tauto

theorem grove_pin_read (P : Reading (readBack (catIso (Grove f))))
    {H : Set (J → Input)} (m : MeasurableSet H) :
    massAt ((pinLaw b (c ∘ d)).prod (inputs b a J)) (univ ×ˢ H)
      (pinImage b a hb ha (c ∘ d) J s.d _
        (groveJ f hi b a hb ha _ ((p.concat q).val f))) =
      P.value (rowMeasure f (p.concat q) ((pinLaw b (c ∘ d)).prod (inputs b a J))
        (univ ×ˢ H) (pinTuple I J s.d)) := by
  have h := onSpace_input (catIso (Grove f)) (pin_meas s.d)
    (pin_ns (J := J) b a hb ha (c ∘ d) s.d) (groveJ f hi b a hb ha _ ((p.concat q).val f))
    ((p.concat q).meas f) (groveJ_read f hi b a hb ha _)
  exact onSpace_mass (catIso (Grove f)) _ P _ _ h (MeasurableSet.univ.prod m)

theorem grove_mount_read (P : Reading (readBack (catIso (Grove f))))
    {H : Set (J → Input)} (m : MeasurableSet H) :
    massAt (inputs b a J) H (groveRead f hi b a hb ha F J
      (tupleMap f (d.sumMap (Function.Embedding.refl J)) ((p.concat q).val f))) =
      (cutOp ((groveCol f hi F).right (tupleMap f d (p.val f)))).run
        ((along (groveCol f hi F).left.toBoundedLatticeHom).run
          (P.value (rowMeasure f q (inputs b a J) H id))) := by
  rw [← tuple_concat,InfHomClass.map_inf,tuple_left,tuple_right,tupleMap_self,
    InfHomClass.map_inf,groveRead_pin,groveRead_extra,inf_comm,mass_cut,mass_lift _ m,
    onSpace_mass (catIso (Grove f)) _ P _ (q.meas f) (groveJ_read f hi b a hb ha _) m]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
