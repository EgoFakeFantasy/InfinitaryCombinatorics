import Formalizations.UniversalNull.WindowLanguage

/-! Interpreting the finite prefix and clopen operations at each
Boolean quotient point. The fixed prefix length here is a standard
numeral. The universal closure over lengths uses packet_all. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Prove visibility by composing the primitive reading rules. -/
macro "visible_names" : tactic => `(tactic|
  (repeat' first
    | assumption
    | apply Visible.rel
    | apply Visible.equal
    | apply Visible.sub
    | apply Visible.edge
    | apply Visible.ternary
    | apply Visible.pair
    | apply Visible.neg
    | apply Visible.conj
    | apply Visible.iff
    | apply Visible.disj
    | apply Visible.imp
    | (apply Visible.all; intro)
    | (apply Visible.ex; intro)))

variable (U : Viewer B)

theorem Viewer.prefix_eq (k : ℕ) (x y : ℕ → B) :
    SamePrefix_d U.model (U.proj (checkNat k)) (U.proj (bitSet x)) (U.proj (bitSet y)) ↔
      SameThrough k (pointName x U.stone) (pointName y U.stone) := by
  have e (n) : (U.model.mem (U.proj (checkNat n)) (U.proj (bitSet x)) ↔
      U.model.mem (U.proj (checkNat n)) (U.proj (bitSet y))) ↔
      pointName x U.stone n = pointName y U.stone n := by
    rw [U.bit_mem,U.bit_mem,← Bool.eq_iff_iff]
  constructor
  · rintro ⟨a,b⟩ n l
    rcases l.eq_or_lt with rfl|t
    · exact (e _).mp a
    exact (e _).mp (b _ (U.lt_check t))
  intro g
  refine ⟨(e _).mpr (g _ le_rfl),fun i h => ?_⟩
  obtain ⟨n,l,rfl⟩ := U.check_cases h
  exact (e _).mpr (g _ l.le)

theorem Viewer.thin_iff (k : ℕ) (W : Window) :
    ThinCell_d U.model (U.proj (checkNat k)) (U.proj (windowName B W)) ↔ Narrow k W := by
  constructor
  · intro h n l x a y b
    have e := (U.prefix_eq _ _ _).mp
      (h _ ((U.ground_mem x W).mpr a) _ ((U.ground_mem y W).mpr b)) n l
    simpa only [plainBits_point] using e
  intro h x a y b
  obtain ⟨t,rfl⟩ := U.all_bitSets (U.window_sub W x a)
  obtain ⟨s,rfl⟩ := U.all_bitSets (U.window_sub W y b)
  exact (U.prefix_eq _ _ _).mpr fun n l => h n l _ ((U.window_mem _ _).mp a)
    _ ((U.window_mem _ _).mp b)

theorem Viewer.determined (W : Window) :
    Determined_d U.model (U.proj omegaPacket) (U.proj (powerName B))
      (U.proj (windowName B W)) := by
  obtain ⟨n,k⟩ := window_determined W
  refine ⟨_,U.check_mem n,fun x hx y hy p => ?_⟩
  obtain ⟨t,rfl⟩ := U.all_bitSets hx
  obtain ⟨s,rfl⟩ := U.all_bitSets hy
  rw [U.window_mem,U.window_mem]
  exact k _ _ ((U.prefix_eq n t s).mp p)

theorem Viewer.apart_iff (W V : Window) :
    ApartCell_d U.model (U.proj (windowName B W)) (U.proj (windowName B V)) ↔
      Disjoint (W : Set Bits) V := by
  rw [Set.disjoint_left]
  constructor
  · intro h x a b
    exact h _ ((U.ground_mem _ _).mpr a) ((U.ground_mem _ _).mpr b)
  intro h x a b
  obtain ⟨t,rfl⟩ := U.all_bitSets (U.window_sub W x a)
  exact h ((U.window_mem _ _).mp a) ((U.window_mem _ _).mp b)

theorem Viewer.join_cell (W V : Window) :
    JoinCell_d U.model (U.proj (windowName B W)) (U.proj (windowName B V))
      (U.proj (windowName B (W ⊔ V))) := by
  intro x
  by_cases h : U.model.mem x (U.proj (powerName B))
  · obtain ⟨t,rfl⟩ := U.all_bitSets h
    rw [U.window_mem,U.window_mem,U.window_mem]
    rfl
  exact iff_of_false (fun k => h (U.window_sub _ x k))
    (fun k => h (k.elim (U.window_sub W x) (U.window_sub V x)))

theorem Viewer.join_iff (W V T : Window) :
    JoinCell_d U.model (U.proj (windowName B W)) (U.proj (windowName B V))
      (U.proj (windowName B T)) ↔ W ⊔ V = T := by
  refine ⟨fun h => window_separated B U (U.extensional.eq_of_same_members _ _
    fun x => (U.join_cell W V x).trans (h x).symm),?_⟩
  rintro rfl
  exact U.join_cell W V

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
