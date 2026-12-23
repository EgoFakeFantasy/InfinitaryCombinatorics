import Formalizations.UniversalNull.ChooseLayers
import Formalizations.UniversalNull.OpenIntersections
import Mathlib.Topology.GDelta.Basic

/-! Outer nullity is equivalent to a single internally coded null
G-delta hull, chosen separately for each law. Interpret a code by a
genuine ambient Borel set and also by a set in the extension. -/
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

theoremₛ decode_hull {M : Structure.{u}} (Z : M.Models ZFC) (w P C F : M.Domain) :
    ∃ X, ∀ x, M.mem x X ↔ M.mem x P ∧ ∀ n, M.mem n w →
      ∃ S, Entry_d M n S F ∧ ∃ W, M.mem W C ∧ M.mem W S ∧ M.mem x W := by
  obtainₛ X,h := ⟪x ∈ P | ∀ n ∈ w, ∃ S, entry_sat_l(n,S,F) ∧ ∃ W ∈ C, W ∈ S ∧ x ∈ W⟫
  exact ⟨X,h⟩

variable {V : StandardWorld.{u}} {H : Set Bits}

theorem StandardWorld.codedGdelta.gdelta (c : V.codedGdelta H) : IsGδ H := by
  obtain ⟨S,_,rfl⟩ := c
  exact isGδ_iff_eq_iInter_nat.mpr ⟨fun i => V.openRow (S i),
    fun i => V.open_actual (V.code_row _),rfl⟩

theorem StandardWorld.codedGdelta.internal (c : V.codedGdelta H) :
    ∃ X, V.model.MemberSubset X V.P ∧ V.traceBits X = V.traceBits V.P ∩ H := by
  obtain ⟨S,⟨F,Q,fn,a⟩,rfl⟩ := c
  obtain ⟨X,k⟩ := decode_hull V.zfc V.w V.P V.C F
  refine ⟨X,fun i h => ((k i).mp h).1,Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨i,p,m,rfl⟩
    refine ⟨⟨i,p,p,rfl⟩,mem_iInter.mpr fun n => ?_⟩
    obtain ⟨R,b,W,d,g,u⟩ := ((k i).mp m).2 _ (V.check_mem n)
    obtain rfl := fn.1.2 _ _ _ b (a n)
    obtain ⟨A,rfl⟩ := V.ordinary_window d
    exact (V.open_mem _ _).mpr ⟨A,g,(V.win_trace p A).mpr u⟩
  rintro ⟨⟨i,p,_,rfl⟩,h⟩
  refine ⟨i,p,(k i).mpr ⟨p,?_⟩,rfl⟩
  intro j d
  obtain ⟨n,rfl⟩ := V.ordinary_nat d
  obtain ⟨W,m,t⟩ := (V.open_mem (S n) _).mp (mem_iInter.mp h n)
  exact ⟨S n,a n,_,V.win_mem W,m,(V.win_trace p W).mp t⟩

theorem StandardWorld.codedGdelta.outer_le (c : V.codedGdelta H) (μ : Measure Bits)
    [IsFiniteMeasure μ] {X} (s : X ⊆ H) : V.outer μ X ≤ μ H := by
  obtain ⟨S,_,rfl⟩ := c
  exact V.outer_le_inter μ (fun i => V.code_row (S i)) s

variable (r : Ruler V)

include r in
theorem Ruler.hull_iff {μ : Measure Bits} [IsFiniteMeasure μ] (m : V.hasMeasure μ)
    {X} (s : V.model.MemberSubset X V.P) :
    V.outer μ (V.traceBits X) = 0 ↔
      ∃ H, V.codedGdelta H ∧ V.traceBits X ⊆ H ∧ μ H = 0 := by
  constructor
  · intro h
    obtain ⟨S,c,l⟩ := r.choose_open_rows m s h
    let O n := V.openRow (S n)
    refine ⟨⋂ n, O n,⟨S,c,rfl⟩,fun _ d => mem_iInter.mpr fun n => (l n).1 d,?_⟩
    by_contra t
    obtain ⟨j,q⟩ := small_budget (pos_iff_ne_zero.mpr t)
    exact q.not_ge ((measure_mono (iInter_subset O j)).trans (l j).2)
  rintro ⟨H,c,k,h⟩
  exact nonpos_iff_eq_zero.mp ((c.outer_le μ k).trans_eq h)

include r in
theorem Ruler.all_hulls {X} (s : V.model.MemberSubset X V.P) :
    V.nullForAll (V.traceBits X) ↔
    ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
      ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0 := by
  constructor
  · intro h μ a b m
    obtain ⟨H,c,k,l⟩ := (r.hull_iff m s).mp (h μ a b m)
    exact ⟨H,c,c.gdelta,k,l⟩
  intro h μ a b m
  obtain ⟨H,c,_,k,l⟩ := h μ a b m
  exact (r.hull_iff m s).mpr ⟨H,c,k,l⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
