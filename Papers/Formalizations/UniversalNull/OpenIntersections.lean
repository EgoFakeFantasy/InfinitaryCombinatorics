import Mathlib.MeasureTheory.Measure.Continuity
import Formalizations.UniversalNull.CantorOpenCompact

/-! Coded opens are closed under finite intersections. Compactness
takes care of the points outside the model. This gives continuity
from above for computing the cost of a countable intersection. -/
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

theoremₛ collect_common_windows {M : Structure.{u}} (Z : M.Models ZFC) (C X Y : M.Domain) :
    ∃ T, ∀ W, M.mem W T ↔ M.mem W C ∧ M.MemberSubset W X ∧ M.MemberSubset W Y := by
  obtainₛ T,h := ⟪W ∈ C | W ⊆ X ∧ W ⊆ Y⟫
  exact ⟨T,h⟩

variable (V : StandardWorld.{u})

theorem StandardWorld.inter_open {O L} (a : V.codedOpen O) (b : V.codedOpen L) :
    V.codedOpen (O ∩ L) := by
  obtain ⟨R,rfl⟩ := (V.codedOpen_iff _).mp a
  obtain ⟨S,rfl⟩ := (V.codedOpen_iff _).mp b
  obtain ⟨X,_,x⟩ := V.read_open R
  obtain ⟨Y,_,y⟩ := V.read_open S
  obtain ⟨T,k⟩ := collect_common_windows V.zfc V.C X Y
  refine (V.codedOpen_iff _).mpr ⟨T,Set.ext fun z => ?_⟩
  rw [V.open_mem]
  constructor
  · rintro ⟨W,m,q⟩
    obtain ⟨_,u,v⟩ := (k _).mp m
    have p i (h : V.model.mem i (V.win W)) := ((V.win_spec W i).mp h).1
    exact ⟨V.compact_cover (W := W) (S := R)
      (fun i h => (x i (p i h)).mpr (u i h)) q,
      V.compact_cover (W := W) (S := S) (fun i h => (y i (p i h)).mpr (v i h)) q⟩
  rintro ⟨f,g⟩
  obtain ⟨W,m,q⟩ := (V.open_mem R z).mp f
  obtain ⟨A,n,t⟩ := (V.open_mem S z).mp g
  refine ⟨W ⊓ A,(k _).mpr ⟨V.win_mem _,?_,?_⟩,q,t⟩
  · intro i h
    obtain ⟨p,d,_⟩ := (V.win_spec (W ⊓ A) i).mp h
    exact (x i p).mp ((V.open_mem R _).mpr ⟨W,m,d⟩)
  intro i h
  obtain ⟨p,_,d⟩ := (V.win_spec (W ⊓ A) i).mp h
  exact (y i p).mp ((V.open_mem S _).mpr ⟨A,n,d⟩)

theorem StandardWorld.partial_open {O : ℕ → Set Bits} (h : ∀ i, V.codedOpen (O i))
    (n : ℕ) : V.codedOpen (⋂ i ≤ n, O i) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    have e : (⋂ i ≤ n+1, O i) = (⋂ i ≤ n, O i) ∩ O (n+1) := by
      ext x
      simp only [mem_iInter,mem_inter_iff]
      exact ⟨fun a => ⟨fun i b => a i (by omega),a _ le_rfl⟩,
        fun ⟨a,b⟩ i c => c.eq_or_lt.elim (fun d => d.symm ▸ b)
          (fun d => a _ (Nat.lt_succ_iff.mp d))⟩
    rw [e]
    exact V.inter_open ih (h _)

theorem StandardWorld.outer_le_inter (μ : Measure Bits) [IsFiniteMeasure μ]
    {O : ℕ → Set Bits} (h : ∀ i, V.codedOpen (O i)) {X} (s : X ⊆ ⋂ i, O i) :
    V.outer μ X ≤ μ (⋂ i, O i) := by
  rw [measure_iInter_eq_iInf_measure_iInter_le
    (fun i => (V.open_actual (h i)).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top μ _⟩]
  refine le_iInf fun n => V.outer_le μ (V.partial_open h n) ?_
  exact fun x m => mem_iInter.mpr fun i =>
    mem_iInter.mpr fun _ => mem_iInter.mp (s m) i

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
