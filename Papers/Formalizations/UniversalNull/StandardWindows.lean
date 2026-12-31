import Formalizations.UniversalNull.StandardBits
import Formalizations.UniversalNull.WindowClosure

/-! The window family decodes to exactly the clopens. An internal
subset determined by a prefix extends to the union of the corresponding
ambient cylinders, even when most of their points are outside the model. -/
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

def StandardWorld.realizes (W : Window) :=
  ∃ T, U.model.mem T U.C ∧
    ∀ i, U.model.mem i T ↔ U.model.mem i U.P ∧ U.read i ∈ W

theorem StandardWorld.closed : WindowClosure U.realizes := by
  obtain ⟨_,_,z,m,_,_,a,b,c⟩ := U.windows
  refine ⟨⟨U.E,m,fun i => iff_of_false (z i) (fun h => h.2)⟩,?_,?_,?_⟩
  · intro n
    obtain ⟨T,k,g⟩ := a _ (U.check_mem n)
    exact ⟨T,k,fun i => (g i).trans (and_congr_right' (U.digit i n).symm)⟩
  · rintro W ⟨T,k,g⟩
    obtain ⟨V,l,e⟩ := b T k
    refine ⟨V,l,fun i => (e i).trans ?_⟩
    rw [g]
    exact and_congr_right fun h => not_congr (and_iff_right h)
  rintro W V ⟨S,k,g⟩ ⟨T,l,h⟩
  obtain ⟨R,p,e⟩ := c S k T l
  refine ⟨R,p,fun i => (e i).trans ?_⟩
  rw [g,h,← and_or_left]
  rfl

def StandardWorld.win (W : Window) := (U.closed.all W).choose

theorem StandardWorld.win_mem (W : Window) : U.model.mem (U.win W) U.C :=
  (U.closed.all W).choose_spec.1

theorem StandardWorld.win_spec (W : Window) (i : U.model.Domain) :
    U.model.mem i (U.win W) ↔ U.model.mem i U.P ∧ U.read i ∈ W :=
  (U.closed.all W).choose_spec.2 i

theorem StandardWorld.full_window : U.win ⊤ = U.P :=
  U.extensional.eq_of_same_members _ _ fun i =>
    (U.win_spec _ i).trans ⟨And.left,fun h => ⟨h,trivial⟩⟩

theorem StandardWorld.empty_window : U.win ⊥ = U.E :=
  U.extensional.eq_of_same_members _ _ fun i =>
    iff_of_false (fun h => ((U.win_spec _ i).mp h).2) (U.windows.2.2.1 i)

theorem StandardWorld.from_determined {T} (s : U.model.MemberSubset T U.P)
    (d : Determined_d U.model U.w U.P T) : ∃ W, T = U.win W := by
  obtain ⟨i,a,g⟩ := d
  obtain ⟨k,rfl⟩ := U.ordinary_nat a
  let X : Set Bits := {x | ∃ y, U.model.mem y T ∧ SameThrough k x (U.read y)}
  have det : ∀ x y : Bits, SameThrough k x y → (x ∈ X ↔ y ∈ X) := by
    intro x y h
    exact ⟨fun ⟨z,b,e⟩ => ⟨z,b,fun n l => (h n l).symm.trans (e n l)⟩,
      fun ⟨z,b,e⟩ => ⟨z,b,fun n l => (h n l).trans (e n l)⟩⟩
  obtain ⟨W,_,e⟩ := U.closed.realizes X k det
  refine ⟨W,U.extensional.eq_of_same_members _ _ fun t => ?_⟩
  rw [U.win_spec]
  change _ ↔ U.model.mem t U.P ∧ U.read t ∈ (W : Set Bits)
  rw [e]
  refine ⟨fun h => ⟨s _ h,t,h,fun _ _ => rfl⟩,?_⟩
  rintro ⟨b,y,d,p⟩
  exact (g t b y (s _ d) ((U.prefix_eq _ _ _).mpr p)).mpr d

theorem StandardWorld.ordinary_window {T} (m : U.model.mem T U.C) :
    ∃ W, T = U.win W := by
  obtain ⟨s,d⟩ := U.windows.2.2.2.2.2.1 _ m
  exact U.from_determined s d

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
