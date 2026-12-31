import Formalizations.UniversalNull.PriceGraph
import Formalizations.UniversalNull.BorelPrice

/-! Each coded atomless probability has an actual graph on all the
Borel sets of the model. The target is the pre-existing Law_d, with
finite additivity and continuity from below, at its original types. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]

def StandardWorld.agrees (V : StandardWorld.{u}) (μ : Measure Bits) (ν : V.model.Domain) :=
  ∀ X a, Entry_d V.model X a ν → ∃ h : V.unitCode a, h.value = V.price μ X

theorem StandardWorld.price_atom (V : StandardWorld.{u}) (μ : Measure Bits)
    [IsProbabilityMeasure μ] [NoAtoms μ] (m : V.hasMeasure μ) {X}
    (s : V.model.MemberSubset X V.P)
    (h : ∀ i, V.model.mem i X → ∀ j, V.model.mem j X → i = j) : V.price μ X = 0 := by
  by_cases b : ∃ i, V.model.mem i X
  · obtain ⟨i,p⟩ := b
    have d j : V.model.mem j X ↔ j = i :=
      ⟨fun k => h j k i p,fun e => e.symm ▸ p⟩
    exact (V.price_zero X).mpr (V.singleton_null (s i p) d μ inferInstance inferInstance m)
  have e : V.traceBits X = ∅ := eq_empty_of_forall_notMem fun _ ⟨i,_,k,_⟩ => b ⟨i,k⟩
  rw [StandardWorld.price,e,V.cost_zero]

variable (r : Ruler V)

include r in
theorem Ruler.write_borel_law [NoAtoms μ] (m : V.hasMeasure μ) :
    ∃ ν, Laws.Law_d V.pairing V.w V.P ν ∧ V.agrees μ ν := by
  obtain ⟨t,e⟩ := (r.coded_iff μ).mpr m
  obtain ⟨ν,a,b,c⟩ := price_relation V.zfc (r.price_function_exists e)
  have g : V.agrees μ ν :=
    fun X R h => r.price_function_read e (c X R h).2.1 (c X R h).2.2
  refine ⟨ν,⟨a,b,?_,?_,?_⟩,g⟩
  · intro X R h
    obtain ⟨k,p⟩ := g X R h
    refine ⟨(c X R h).1,k,?_,?_⟩
    · intro d z
      have w := k.positive.mp z
      rw [p,V.price_atom μ m (c X R h).1.1 d] at w
      exact lt_irrefl _ w
    rintro rfl S (s : V.unitCode S)
    exact (s.order k).mpr (by rw [p,V.price_space]; exact s.bounds.2)
  · intro X Y W A B C u v w i d
    obtain ⟨x,p⟩ := g X A u
    obtain ⟨y,q⟩ := g Y B v
    obtain ⟨z,l⟩ := g W C w
    apply (y.sum z x).mpr
    rw [p,q,l]
    exact r.price_difference m (c _ _ v).1 i d
  intro I X A B cnt rise un u (t' : V.unitCode B) ub
  obtain ⟨x,p⟩ := g X A u
  apply (x.order t').mpr
  rw [p]
  apply r.directed_cost m cnt un rise.1 rise.2
  intro Y y
  obtain ⟨S,k,d⟩ := ub Y y
  obtain ⟨s,f⟩ := g Y S k
  rw [← f]
  exact (s.order t').mp d

theorem StandardWorld.agrees.zero {ν} (g : V.agrees μ ν) (l : Laws.Law_d V.pairing V.w V.P ν)
    (X : V.model.Domain) :
    Laws.Negligible_d V.model ν X ↔
      Borel_d V.pairing V.w V.P X ∧ V.outer μ (V.traceBits X) = 0 := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨k,p⟩ := g X a b
    exact ⟨(l.2.2.1 X a b).1,(V.price_zero _).mp
      (p.symm.trans (le_antisymm (le_of_not_gt (mt k.positive.mpr h)) k.bounds.1))⟩
  rintro ⟨b,h⟩
  obtain ⟨a,d⟩ := l.1 _ b
  obtain ⟨k,p⟩ := g X a d
  exact ⟨a,d,fun z => (k.positive.mp z).ne (p.trans ((V.price_zero _).mpr h)).symm⟩

include r in
theorem Ruler.of_outer_zero {X} (g : Laws.OuterZero_d V.pairing V.w V.P X) :
    V.nullForAll (V.traceBits X) := by
  intro ν o a m
  obtain ⟨L,l,k⟩ := r.write_borel_law m
  obtain ⟨Y,s,h⟩ := g.2 L l
  obtain ⟨_,e⟩ := (k.zero l Y).mp h
  exact bot_unique ((V.outer_mono ν ((V.trace_subset g.1).mpr s)).trans_eq e)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
