import Formalizations.UniversalNull.OuterCost

/-! The strict upper cut of the outer mass is definable on all
internal subsets. The witness is a clopen family with a single
rational bound on its finite unions. -/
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

set_predicate CoveredRow_d / coveredRow_m (P C E X S) in M :=
  ⟪E ∈ S ∧ JoinClosed_d(C,S) ∧ RowCovers_d(P,C,X,S)⟫

set_predicate RowAtMost_d / rowAtMost_m (C t S x) in M :=
  ⟪∀ W ∈ C, W ∈ S → EdgeRel_d(t,W,x)⟫

set_predicate PriceLess_d / priceLess_m (P C E D L t X q) in M :=
  ⟪∃ x ∈ D, EdgeRel_d(L,x,q) ∧ ∃ S, CoveredRow_d(P,C,E,X,S) ∧ RowAtMost_d(C,t,S,x)⟫
end

variable {V : StandardWorld.{u}} {μ : Measure Bits} [IsProbabilityMeasure μ]
  {t : V.model.Domain}

theorem StandardWorld.covered_row (V : StandardWorld.{u}) (X S : V.model.Domain) :
    CoveredRow_d V.model V.P V.C V.E X S ↔
      V.basisRow S ∧ V.traceBits X ⊆ V.openRow S := by
  unfold CoveredRow_d
  rw [← V.empty_window,V.row_joins,V.row_covers,and_assoc.symm]
  apply and_congr_right
  intro _
  exact ⟨fun h x p => (V.open_mem S x).mpr (h x p),
    fun h x p => (V.open_mem S x).mp (h p)⟩

theorem StandardWorld.row_bound (V : StandardWorld.{u}) {S : V.model.Domain}
    (m : V.basisRow S) (q : ℝ) :
    (∀ W ∈ V.traceRow S, μ.real (W : Set Bits) ≤ q) ↔ μ.real (V.openRow S) ≤ q := by
  constructor
  · intro h
    have z := (show 0 ≤ μ.real ((⊥ : Window) : Set Bits) from ENNReal.toReal_nonneg).trans
      (h _ m.1)
    have a : μ (V.openRow S) ≤ ENNReal.ofReal q := by
      rw [V.open_mass m]
      exact iSup_le fun W =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) z).mpr (h W.val W.property)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) z).mp a
  intro h W a
  exact (measureReal_mono (fun x m => (V.open_mem _ x).mpr ⟨W,a,m⟩)).trans h

variable (r : Ruler V)

theorem Ruler.row_le (e : r.cuts t = lawCuts μ) {S} (m : V.basisRow S) (q : ℚ) :
    RowAtMost_d V.model V.C t S (r.num q) ↔ μ.real (V.openRow S) ≤ (q : ℝ) := by
  unfold RowAtMost_d
  rw [StandardWorld.forall_clopen,← V.row_bound m]
  change (∀ W ∈ V.traceRow S, r.cuts t W q) ↔ _
  rw [e]
  rfl

theorem Ruler.price_lt (e : r.cuts t = lawCuts μ) (X : V.model.Domain) (q : ℚ) :
    PriceLess_d V.model V.P V.C V.E r.D r.L t X (r.num q) ↔ V.price μ X < (q : ℝ) := by
  constructor
  · rintro ⟨x,h,l,S,m,a⟩
    obtain ⟨p,rfl⟩ := r.num_all h
    obtain ⟨b,c⟩ := (V.covered_row X S).mp m
    have d := (r.num_lt _ _).mp l
    exact ((V.cost_le μ ⟨S,b,rfl⟩ c).trans ((r.row_le e b _).mp a)).trans_lt
      (by exact_mod_cast d)
  intro h
  obtain ⟨p,u,v⟩ := exists_rat_btwn h
  obtain ⟨_,⟨S,m,rfl⟩,s,k⟩ := V.cost_approx μ u
  exact ⟨_,r.num_mem p,(r.num_lt p q).mpr (by exact_mod_cast v),S,
    (V.covered_row X S).mpr ⟨m,s⟩,(r.row_le e m p).mpr k.le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
