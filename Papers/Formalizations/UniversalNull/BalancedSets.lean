import Formalizations.UniversalNull.OuterCost

/-! A set and its relative complement split the total mass if their
costs sum to at most one. Submodularity gives stability under finite
unions and the splitting identity for every test set. -/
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

variable (V : StandardWorld.{u}) (μ : Measure Bits)

def StandardWorld.balanced (X : Set Bits) : Prop :=
  V.cost μ X + V.cost μ (V.traceBits V.P \ X) ≤ 1

theorem StandardWorld.trace_sub (X : V.model.Domain) : V.traceBits X ⊆ V.traceBits V.P := by
  rintro _ ⟨i,p,_,rfl⟩
  exact ⟨i,p,p,rfl⟩

variable [IsProbabilityMeasure μ]

theorem StandardWorld.cost_zero : V.cost μ ∅ = 0 := by
  have v : V.traceBits (V.win ⊥) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨i,p,m,_⟩
    exact ((V.win_spec ⊥ i).mp m).2
  rw [V.cost_eq_zero μ,← v,V.window_mass]
  simp

theorem StandardWorld.cover_cost {X Y} (h : V.traceBits V.P ⊆ X ∪ Y) :
    1 ≤ V.cost μ X + V.cost μ Y := by
  have a : V.cost μ (V.traceBits V.P) = 1 := V.price_space μ
  linarith [V.cost_mono μ h,V.cost_submodular μ X Y,(V.cost_bounds μ (X ∩ Y)).1]

theorem StandardWorld.balanced_empty : V.balanced μ ∅ := by
  unfold StandardWorld.balanced
  rw [V.cost_zero μ,zero_add,sdiff_empty]
  exact (V.cost_bounds μ _).2

theorem StandardWorld.balanced_window (W : Window) :
    V.balanced μ (V.traceBits (V.win W)) := by
  have e : V.traceBits V.P \ V.traceBits (V.win W) = V.traceBits (V.win Wᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨i,p,_,rfl⟩,m⟩
      exact (V.trace_mem p _).mpr ((V.win_trace p _).mp
        (fun b => m ((V.trace_mem p _).mpr ((V.win_trace p W).mp b))))
    rintro ⟨i,p,h,rfl⟩
    exact ⟨⟨i,p,p,rfl⟩,fun b => (V.win_trace p _).mpr h
      ((V.win_trace p W).mpr ((V.trace_mem p _).mp b))⟩
  unfold StandardWorld.balanced StandardWorld.cost
  rw [e,V.window_mass,V.window_mass]
  change μ.real (W : Set Bits) + μ.real (W : Set Bits)ᶜ ≤ 1
  rw [probReal_compl_eq_one_sub W.isClopen.isOpen.measurableSet]
  linarith

variable {V μ} {X Y : Set Bits}

theorem StandardWorld.balanced.split (h : V.balanced μ X) (s : Y ⊆ V.traceBits V.P) :
    V.cost μ (Y ∩ X) + V.cost μ (Y \ X) = V.cost μ Y := by
  have a : V.traceBits V.P ⊆ (Y ∪ X) ∪ (V.traceBits V.P \ X) := by
    grind
  have m : (Y ∪ X) ∩ (V.traceBits V.P \ X) = Y \ X := by
    ext z
    simp only [mem_inter_iff,mem_union,Set.mem_sdiff]
    exact ⟨fun k => ⟨k.1.resolve_right k.2.2,k.2.2⟩,fun k => ⟨.inl k.1,s k.1,k.2⟩⟩
  have c : 1 ≤ V.cost μ ((Y ∪ X) ∪ (V.traceBits V.P \ X)) := by
    exact (show 1 = V.cost μ (V.traceBits V.P) from (V.price_space μ).symm).le.trans
      (V.cost_mono μ a)
  have e := V.cost_submodular μ (Y ∪ X) (V.traceBits V.P \ X)
  rw [m] at e
  have eq : Y ∩ X ∪ (Y \ X) = Y := by ext x; simp
  have g := V.cost_submodular μ (Y ∩ X) (Y \ X)
  rw [eq] at g
  unfold StandardWorld.balanced at h
  linarith [V.cost_submodular μ Y X,(V.cost_bounds μ (Y ∩ X ∩ (Y \ X))).1]

theorem StandardWorld.balanced.union (h : V.balanced μ X) (k : V.balanced μ Y) :
    V.balanced μ (X ∪ Y) := by
  let P := V.traceBits V.P
  have a : P ⊆ X ∩ Y ∪ (P \ X ∪ (P \ Y)) := by
    intro z e
    by_cases u : z ∈ X
    · by_cases v : z ∈ Y
      · exact .inl ⟨u,v⟩
      exact .inr (.inr ⟨e,v⟩)
    exact .inr (.inl ⟨e,u⟩)
  have m : P \ (X ∪ Y) = (P \ X) ∩ (P \ Y) := by ext z; simp; tauto
  change V.cost μ (X ∪ Y) + V.cost μ (P \ (X ∪ Y)) ≤ 1
  rw [m]
  change V.cost μ X + V.cost μ (P \ X) ≤ 1 at h
  change V.cost μ Y + V.cost μ (P \ Y) ≤ 1 at k
  linarith [V.cover_cost μ a,V.cost_submodular μ X Y,
    V.cost_submodular μ (P \ X) (P \ Y)]

theorem StandardWorld.balanced.diff (h : V.balanced μ X) :
    V.balanced μ (V.traceBits V.P \ X) := by
  have s : V.traceBits V.P \ (V.traceBits V.P \ X) ⊆ X := by
    intro x k
    exact Classical.byContradiction fun a => k.2 ⟨k.1,a⟩
  unfold StandardWorld.balanced at *
  linarith [V.cost_mono μ s]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
