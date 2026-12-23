import Formalizations.UniversalNull.StandardWindows

/-! Joint tests on finitely many clopens can be checked on the
internal reals. In particular this detects disjointness, joins and
diameter bounds in both directions. -/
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

variable (U : StandardWorld.{u})

theorem StandardWorld.match_point (W : Window) {x : Bits} (h : x ∈ W) (k : ℕ) :
    ∃ y, U.model.mem y (U.win W) ∧ SameThrough k (U.read y) x := by
  obtain ⟨m,d⟩ := window_determined W
  obtain ⟨y,p,e⟩ := U.pattern x (max m k + 1)
  have g : SameThrough m (U.read y) x := fun i h =>
    e i (Nat.lt_succ_iff.mpr (h.trans (le_max_left _ _)))
  exact ⟨y,(U.win_spec W y).mpr ⟨p,(d _ _ g).mpr h⟩,fun i l =>
    e i (Nat.lt_succ_iff.mpr (l.trans (le_max_right _ _)))⟩

theorem StandardWorld.win_mono {W V : Window} (h : U.model.MemberSubset (U.win W) (U.win V)) :
    W ≤ V := by
  intro x a
  obtain ⟨m,g⟩ := window_determined V
  obtain ⟨y,b,p⟩ := U.match_point W a m
  exact (g _ _ p).mp ((U.win_spec V y).mp (h _ b)).2

theorem StandardWorld.win_inj : Function.Injective U.win := by
  intro W V e
  exact le_antisymm (U.win_mono fun _ a => e ▸ a) (U.win_mono fun _ a => e.symm ▸ a)

theorem StandardWorld.apart_iff (W V : Window) :
    ApartCell_d U.model (U.win W) (U.win V) ↔ Disjoint (W : Set Bits) V := by
  rw [Set.disjoint_left]
  constructor
  · intro h x a b
    obtain ⟨y,m,_⟩ := U.match_point (W ⊓ V) (x := x) ⟨a,b⟩ 0
    obtain ⟨p,c,d⟩ := (U.win_spec (W ⊓ V) y).mp m
    exact h _ ((U.win_spec W y).mpr ⟨p,c⟩) ((U.win_spec V y).mpr ⟨p,d⟩)
  intro h i a b
  exact h ((U.win_spec W i).mp a).2 ((U.win_spec V i).mp b).2

theorem StandardWorld.join_iff (W V T : Window) :
    JoinCell_d U.model (U.win W) (U.win V) (U.win T) ↔ W ⊔ V = T := by
  have g : JoinCell_d U.model (U.win W) (U.win V) (U.win (W ⊔ V)) := by
    intro i
    rw [U.win_spec,U.win_spec,U.win_spec,← and_or_left]
    rfl
  refine ⟨fun h => U.win_inj (U.extensional.eq_of_same_members _ _
    fun i => (g i).trans (h i).symm),?_⟩
  rintro rfl
  exact g

theorem StandardWorld.thin_iff (k : ℕ) (W : Window) :
    ThinCell_d U.model (U.nat k) (U.win W) ↔ Narrow k W := by
  constructor
  · intro h i l x a y b
    obtain ⟨s,p,e⟩ := U.match_point W a k
    obtain ⟨t,q,f⟩ := U.match_point W b k
    exact (e i l).symm.trans (((U.prefix_eq k s t).mp (h s p t q) i l).trans (f i l))
  intro h x a y b
  exact (U.prefix_eq k x y).mpr fun i l =>
    h i l _ ((U.win_spec W x).mp a).2 _ ((U.win_spec W y).mp b).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
