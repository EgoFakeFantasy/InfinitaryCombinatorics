import Formalizations.UniversalNull.RationalPrices

/-! The approximation predicate uses a natural index in the model.
It specifies one clopen family for a whole set and compares the open
mass with the infimum by quantifying over rational strict upper bounds. -/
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

set_predicate ApproxRow_d / approxRow_m (P C E D L A d t X j S) in M :=
  ⟪CoveredRow_d(P,C,E,X,S) ∧ ∀ q ∈ D, PriceLess_d(P,C,E,D,L,t,X,q) →
    ∀ y ∈ D, EdgeRel_d(d,j,y) → ∀ z ∈ D, TernaryRel_d(A,q,y,z) → RowAtMost_d(C,t,S,z)⟫

set_predicate ApproxPick_d / approxPick_m (P C E D L A d t J X S) in M :=
  ⟪∃ j, entry_sat_l(X,j,J) ∧ ApproxRow_d(P,C,E,D,L,A,d,t,X,j,S)⟫
end

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]
  {t : V.model.Domain} (r : Ruler V)

theorem Ruler.approx_row (e : r.cuts t = lawCuts μ) (X : V.model.Domain) (j : ℕ) (S) :
    ApproxRow_d V.model V.P V.C V.E r.D r.L r.A r.d t X (V.nat j) S ↔
      V.basisRow S ∧ V.traceBits X ⊆ V.openRow S ∧
        μ.real (V.openRow S) ≤ V.price μ X + (precision j : ℝ) := by
  constructor
  · rintro ⟨m,g⟩
    obtain ⟨a,b⟩ := (V.covered_row _ _).mp m
    refine ⟨a,b,?_⟩
    by_contra! k
    obtain ⟨q,l,h⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr k)
    have u := g _ (r.num_mem q) ((r.price_lt e X q).mpr l)
      _ (r.num_mem _) (r.half_exact j) _ (r.num_mem _) ((r.num_sum _ _ _).mpr rfl)
    have p := (r.row_le e a _).mp u
    rw [Rat.cast_add] at p
    linarith
  rintro ⟨a,b,g⟩
  refine ⟨(V.covered_row _ _).mpr ⟨a,b⟩,?_⟩
  intro x hx m y hy l z hz p
  obtain ⟨q,rfl⟩ := r.num_all hx
  obtain ⟨u,rfl⟩ := r.num_all hy
  obtain ⟨v,rfl⟩ := r.num_all hz
  have d := (r.num_sum _ _ _).mp p
  apply (r.row_le e a _).mpr
  rw [← d,← r.half_at j u l,Rat.cast_add]
  exact g.trans (add_le_add_left ((r.price_lt e X q).mp m).le _)

theorem Ruler.approx_exists (e : r.cuts t = lawCuts μ) (X : V.model.Domain) (j : ℕ) :
    ∃ S, V.model.MemberSubset S V.C ∧
      ApproxRow_d V.model V.P V.C V.E r.D r.L r.A r.d t X (V.nat j) S := by
  have h : (0 : ℝ) < (precision j : ℝ) := by unfold precision; positivity
  obtain ⟨_,⟨R,m,rfl⟩,d,k⟩ := V.cost_approx μ (X := V.traceBits X)
    (c := V.price μ X + (precision j : ℝ)) (lt_add_of_pos_right _ h)
  obtain ⟨S,_,a,_⟩ := collect_window_rows V.zfc V.P V.C R
  have eq : V.traceRow S = V.traceRow R := Set.ext fun W =>
    (a _).trans (and_iff_right (V.win_mem W))
  refine ⟨S,fun i g => ((a i).mp g).1,(r.approx_row e X j S).mpr ?_⟩
  unfold StandardWorld.basisRow StandardWorld.openRow
  rw [eq]
  exact ⟨m,d,k.le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
