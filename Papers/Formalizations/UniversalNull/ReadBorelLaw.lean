import Formalizations.UniversalNull.BorelLaw
import Formalizations.UniversalNull.CantorWindows
import Formalizations.UniversalNull.ReadRealSum

/-! Read a completely arbitrary internal Borel law on the clopens.
The mesh values have a standard real interpretation. Compactness of
the ambient cube extends this restriction to a Borel probability. -/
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

open Samples

theoremₛ unit_identity {M : Structure.{u}} (Z : M.Models ZFC) (w : M.Domain) :
    ∃ f, M.IsSetFunctionFromTo
      (kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))) f w w ∧
      ∀ i j, Entry_d M i j f → i = j := by
  let J := kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
  obtainₛ f,g,h := ⟪i ∈ w ↦ j ∈ w | i = j⟫ using J
  exact ⟨f,g,fun i j a => ((h i j).mp a).2⟩

variable {V : StandardWorld.{u}} {L : V.model.Domain}

theorem StandardWorld.unit_one (V : StandardWorld.{u}) :
    ∃ a, ∃ h : V.unitCode a, h.value = 1 := by
  obtain ⟨f,g,h⟩ := unit_identity V.zfc V.w
  refine ⟨f,StandardWorld.floor_unit ⟨zero_le_one,le_rfl⟩ g ?_⟩
  intro n k m
  have l := V.check_injective (h _ _ m)
  subst k
  simp

structure LawReading (V : StandardWorld.{u}) (L : V.model.Domain) where
  law : Laws.Law_d V.pairing V.w V.P L
  value : V.model.Domain → ℝ
  read : ∀ X a, Entry_d V.model X a L → ∃ h : V.unitCode a, h.value = value X

theorem read_law (l : Laws.Law_d V.pairing V.w V.P L) : Nonempty (LawReading V L) := by
  classical
  have g (X : V.model.Domain) : ∃ y : ℝ, ∀ a, Entry_d V.model X a L →
      ∃ h : V.unitCode a, h.value = y := by
    by_cases b : Borel_d V.pairing V.w V.P X
    · obtain ⟨a,k⟩ := l.1 _ b
      have j : V.unitCode a := (l.2.2.1 _ _ k).2.1
      refine ⟨j.value,fun s h => ?_⟩
      obtain rfl := l.2.1 _ _ _ h k
      exact ⟨j,rfl⟩
    exact ⟨0,fun a h => (b (l.2.2.1 _ _ h).1).elim⟩
  choose f h using g
  exact ⟨l,f,h⟩

theorem StandardWorld.borel_window (V : StandardWorld.{u}) (W : Window) :
    Borel_d V.pairing V.w V.P (V.win W) :=
  Laws.borel_open V.zfc (CantorMass.open_of_clopen (V.window_clopen (V.win_mem W)))

namespace LawReading
variable (l : LawReading V L)

theorem bounds {X} (b : Borel_d V.pairing V.w V.P X) : 0 ≤ l.value X ∧ l.value X ≤ 1 := by
  obtain ⟨a,k⟩ := l.law.1 _ b
  obtain ⟨j,e⟩ := l.read _ _ k
  rw [← e]
  exact j.bounds

theorem space : l.value V.P = 1 := by
  have b := V.borel_window ⊤
  rw [V.full_window] at b
  obtain ⟨a,k⟩ := l.law.1 _ b
  obtain ⟨j,e⟩ := l.read _ _ k
  obtain ⟨c,h,p⟩ := V.unit_one
  exact (l.bounds b).2.antisymm (by
    rw [← e,← p]
    exact (h.order j).mp ((l.law.2.2.1 _ _ k).2.2.2 rfl c h))

theorem subtract {X Y U} (a : Borel_d V.pairing V.w V.P X)
    (b : Borel_d V.pairing V.w V.P Y) (c : Borel_d V.pairing V.w V.P U)
    (i : V.model.MemberSubset Y X) (d : Laws.Minus_d V.model X Y U) :
    l.value Y + l.value U = l.value X := by
  obtain ⟨r,x⟩ := l.law.1 _ a
  obtain ⟨s,y⟩ := l.law.1 _ b
  obtain ⟨t,u⟩ := l.law.1 _ c
  obtain ⟨g,p⟩ := l.read _ _ x
  obtain ⟨h,q⟩ := l.read _ _ y
  obtain ⟨j,m⟩ := l.read _ _ u
  rw [← p,← q,← m]
  exact (h.sum j g).mp (Laws.subtract V.zfc l.law x y u i d)

theorem probability :
    ∃ μ : Measure Bits, IsProbabilityMeasure μ ∧
      ∀ W : Window, μ.real (W : Set Bits) = l.value (V.win W) := by
  apply clopen_extension (fun W => l.value (V.win W))
  · exact fun W => (l.bounds (V.borel_window W)).1
  · rw [V.full_window,l.space]
  intro W A d
  have f := (V.join_iff W A (W ⊔ A)).mpr rfl
  have g := (V.apart_iff W A).mpr d
  refine (l.subtract (V.borel_window _) (V.borel_window W) (V.borel_window A)
    (fun i h => (f i).mpr (.inl h)) ?_).symm
  intro i
  rw [f i]
  exact ⟨fun h => ⟨.inr h,fun k => g i k h⟩,fun h => h.1.resolve_left h.2⟩

end LawReading

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
