import Formalizations.UniversalNull.HaarFiniteCount
import Formalizations.UniversalNull.ModelGap
import Formalizations.UniversalNull.OpenTraceMass

/-! The existing library uses the bound 2⁻ᵏ on all clopen subsets of
an open set. The comparison tables start at k = 1. The omitted test at
k = 0 follows from the first test. -/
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

variable (U : StandardWorld.{u})

theorem StandardWorld.nat_subset (a b : ℕ) :
    U.model.MemberSubset (U.nat a) (U.nat b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! k
    exact KP.mem_irrefl_d U.kp _ (h _ (U.lt_check k))
  intro h i k
  obtain ⟨j,l,rfl⟩ := U.check_cases k
  exact U.lt_check (l.trans_le h)

theorem StandardWorld.tiny_iff (W : Window) (k : ℕ) :
    CantorMass.Tiny_d U.pairing U.w (U.nat k) (U.win W) ↔
      cantorHaar (W : Set Bits) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  obtain ⟨n,d⟩ := reads_at_some W
  have z := ZFC.models_zf_l U.zfc
  constructor
  · rintro ⟨D,b,i,hi,f⟩
    obtain ⟨m,rfl⟩ := U.ordinary_nat hi
    let l := max n m
    obtain ⟨B,g⟩ := ZF.exists_powerSet z (U.nat l)
    obtain ⟨A,a⟩ := CantorMass.words U.zfc (U.nat l) (U.win W)
    exact (U.upper_haar (reads_at_later d (le_max_left _ m)) b a g).mp
      (f _ (U.check_mem l) ((U.nat_subset m l).mpr (le_max_right _ _)) _ _ g a)
  intro h
  obtain ⟨D,b⟩ := ZF.exists_powerSet z (U.nat k)
  refine ⟨D,b,_,U.check_mem n,?_⟩
  intro i hi s B A g a
  obtain ⟨m,rfl⟩ := U.ordinary_nat hi
  exact (U.upper_haar (reads_at_later d ((U.nat_subset n m).mp s)) b a g).mpr h

theorem StandardWorld.light_iff (Y : U.model.Domain) (k : ℕ) :
    CantorMass.Light_d U.pairing U.w U.P (U.nat k) Y ↔
    ∀ W : Window, U.model.MemberSubset (U.win W) Y →
      cantorHaar (W : Set Bits) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  constructor
  · exact fun g W s => (U.tiny_iff W k).mp (g _ (U.window_clopen (U.win_mem W)) s)
  intro g X c s
  obtain ⟨W,rfl⟩ := U.clopen_window c
  exact (U.tiny_iff W k).mpr (g W s)

theorem StandardWorld.library_null (X : U.model.Domain) :
    CantorMass.Null_d U.pairing U.w U.P X ↔
      U.model.MemberSubset X U.P ∧ U.haarNull (U.traceBits X) := by
  apply and_congr_right
  intro s
  unfold StandardWorld.haarNull
  rw [U.outer_zero]
  constructor
  · intro h j
    obtain ⟨Y,g,l,t⟩ := h _ (U.check_mem (j+1))
    exact (U.read_outer _ s _).mpr ⟨Y,g,t,(U.light_iff _ _).mp l⟩
  intro h i a
  obtain ⟨j,rfl⟩ := U.ordinary_nat a
  obtain ⟨Y,g,t,b⟩ := (U.read_outer _ s _).mp (h j)
  have e := (U.light_iff Y (j+1)).mpr b
  exact ⟨Y,g,fun W c m => CantorMass.soften U.zfc (e W c m)
    ((U.nat_subset _ _).mpr (Nat.le_succ j)) (fun _ l => l),t⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
