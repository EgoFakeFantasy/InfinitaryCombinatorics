import Formalizations.UniversalNull.BalancedSets
import Formalizations.UniversalNull.RationalPrices

/-! The class used for Borel induction must itself be a set of the
model. Rational tests for the two strict upper cuts give that set by
separation from the internal power set of the Cantor space. -/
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

section
variable (M : Structure.{u})
set_predicate BalancedPrice_d / balancedPrice_m (P C E D L A o t X Y) in M :=
  ⟪∀ x ∈ D, ∀ y ∈ D, ∀ s ∈ D, TernaryRel_d(A,x,y,s) → EdgeRel_d(L,o,s) →
    PriceLess_d(P,C,E,D,L,t,X,x) ∨ PriceLess_d(P,C,E,D,L,t,Y,y)⟫
end

theoremₛ balanced_collection {M : Structure.{u}} (Z : M.Models ZFC) (P C E D L A o t : M.Domain) :
    ∃ I, ∀ X, M.mem X I ↔ M.MemberSubset X P ∧
      ∃ Y, (∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X) ∧
        BalancedPrice_d M P C E D L A o t X Y := by
  obtainₛ Q,p := ⟪𝒫(P)⟫
  obtainₛ I,h := ⟪X ∈ Q | ∃ Y, (∀ x, x ∈ Y ↔ x ∈ P ∧ x ∉ X) ∧
    balancedPrice_sat_l(P,C,E,D,L,A,o,t,X,Y)⟫
  exact ⟨I,fun X => (h X).trans (and_congr_left' (p X))⟩

theoremₛ price_relative_compl {M : Structure.{u}} (Z : M.Models ZFC) (P X : M.Domain) :
    ∃ Y, ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X := by
  obtainₛ Y,h := ⟪x ∈ P | x ∉ X⟫
  exact ⟨Y,h⟩

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]
  {t : V.model.Domain} (r : Ruler V)

theorem StandardWorld.trace_diff (V : StandardWorld.{u}) {X Y W}
    (h : ∀ i, V.model.mem i W ↔ V.model.mem i X ∧ ¬ V.model.mem i Y) :
    V.traceBits W = V.traceBits X \ V.traceBits Y := by
  ext x
  constructor
  · rintro ⟨i,p,g,rfl⟩
    obtain ⟨a,b⟩ := (h i).mp g
    exact ⟨⟨i,p,a,rfl⟩,fun k => b ((V.trace_mem p _).mp k)⟩
  rintro ⟨⟨i,p,a,rfl⟩,b⟩
  exact ⟨i,p,(h i).mpr ⟨a,fun k => b ⟨i,p,k,rfl⟩⟩,rfl⟩

theorem Ruler.balanced_iff (e : r.cuts t = lawCuts μ) (X Y) :
    BalancedPrice_d V.model V.P V.C V.E r.D r.L r.A r.o t X Y ↔
      V.price μ X + V.price μ Y ≤ 1 := by
  unfold BalancedPrice_d
  rw [← r.num_one]
  simp only [Ruler.forall_num,r.num_sum,r.num_lt,r.price_lt e,forall_eq']
  constructor
  · intro h
    by_contra! k
    obtain ⟨p,a,b⟩ := exists_rat_btwn (show 1 - V.price μ Y < V.price μ X by linarith)
    obtain ⟨q,c,d⟩ := exists_rat_btwn (show 1 - (p : ℝ) < V.price μ Y by linarith)
    have l : 1 < p + q := by exact_mod_cast (show (1:ℝ) < p + (q:ℝ) by linarith)
    exact (h p q l).elim b.not_gt d.not_gt
  intro h p q k
  have l : (1:ℝ) < p + (q:ℝ) := by exact_mod_cast k
  by_contra! u
  linarith [u.1,u.2]

include r in
theorem Ruler.balanced_class (m : V.hasMeasure μ) :
    ∃ I, ∀ X, V.model.mem X I ↔
      V.model.MemberSubset X V.P ∧ V.balanced μ (V.traceBits X) := by
  obtain ⟨t,e⟩ := (r.coded_iff μ).mpr m
  obtain ⟨I,k⟩ := balanced_collection V.zfc V.P V.C V.E r.D r.L r.A r.o t
  refine ⟨I,fun X => (k X).trans (and_congr_right' ?_)⟩
  constructor
  · rintro ⟨Y,s,h⟩
    unfold StandardWorld.balanced
    rw [← V.trace_diff s]
    exact (r.balanced_iff e X Y).mp h
  intro h
  obtain ⟨Y,s⟩ := price_relative_compl V.zfc V.P X
  refine ⟨Y,s,(r.balanced_iff e X Y).mpr ?_⟩
  unfold StandardWorld.balanced at h
  rw [← V.trace_diff s] at h
  exact h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
