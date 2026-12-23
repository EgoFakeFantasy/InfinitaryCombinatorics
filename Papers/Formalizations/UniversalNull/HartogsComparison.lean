import Formalizations.UniversalNull.CoverData
import Formalizations.UniversalNull.LabelSize
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! Cardinal comparisons inside the same extension. -/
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

variable (V : StandardWorld.{u}) {A B C : V.model.Domain}

theorem StandardWorld.cardinal_maps (g : V.model.IsCardinalOf V.pairing B A) :
    V.atMost B A ∧ V.atMost A B := by
  obtain ⟨j,h⟩ := g.2
  obtain ⟨k,t⟩ := g.2.symm (ZFC.models_zf_l V.zfc) V.pairing
  exact ⟨⟨j,h.1⟩,k,t.1⟩

theorem StandardWorld.into_hartogs (g : V.model.IsHartogsNumber V.pairing B A) :
    V.atMost A B := by
  obtain ⟨a,s⟩ := ZFC.cardinal_rep_l V.pairing V.zfc A
  obtain ⟨i,j⟩ := V.cardinal_maps s
  exact CantorMass.trans V.zfc j
    (CantorMass.inc V.zfc (g.1.transitive.memberSubset ((g.2 _ s.1.1).mpr i)))

theorem StandardWorld.above_hartogs (g : V.model.IsHartogsNumber V.pairing B A)
    (large : ¬ V.atMost C A) : V.atMost B C := by
  obtain ⟨c,s⟩ := ZFC.cardinal_rep_l V.pairing V.zfc C
  obtain ⟨i,j⟩ := V.cardinal_maps s
  rcases KP.ordinal_trichotomy_l V.kp g.1 s.1.1 with e|m|m
  · exact e.symm ▸ i
  · exact CantorMass.trans V.zfc (CantorMass.inc V.zfc (s.1.1.transitive.memberSubset m)) i
  exact (large (CantorMass.trans V.zfc j ((g.2 _ s.1.1).mp m))).elim

theorem StandardWorld.cardinal_sub (g : V.model.IsCardinal V.pairing A)
    (h : V.model.IsOrdinal B) (m : V.atMost A B) : V.model.MemberSubset A B := by
  rcases KP.ordinal_trichotomy_l V.kp g.1 h with e|d|d
  · exact e ▸ fun _ k => k
  · exact h.transitive.memberSubset d
  exact (ZF.cardinal_not_le_member_l V.pairing (ZFC.models_zf_l V.zfc) g d m).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
