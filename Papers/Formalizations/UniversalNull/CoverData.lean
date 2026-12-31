import Formalizations.UniversalNull.CoverWindow
import Formalizations.UniversalNull.ProjectSentence

/-! Convert arbitrary small families into indexed relations in the extension.
Empty rows introduced by scattering are contained in any member of the cover. -/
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

variable {V : StandardWorld.{u}} (r : Ruler V)
include r in
theorem Ruler.single_cover :
    ∃ F, V.atMost F V.P ∧ MeasureCover_d V.pairing V.w V.P F := by
  obtain ⟨F,size,g,k⟩ := singleton_range V.zfc V.P
  refine ⟨F,size,?_,fun x p => (g x).mp p⟩
  intro Y m
  obtain ⟨x,p,h⟩ := k Y m
  exact (r.outerZero_iff Y).mpr ⟨fun y t => ((h y).mp t).symm ▸ p,V.singleton_null p h⟩

include r in
theorem Ruler.scatter_cover {K H} (le : V.atMost H K)
    (cov : MeasureCover_d V.pairing V.w V.P H) :
    ∃ G, UniversalRows_d V.model V.w V.P V.C V.E r.D r.L r.A r.z r.o r.d K G ∧
      ∀ x, V.model.mem x V.P → ∃ i, V.model.mem i K ∧ EdgeRel_d V.model G i x := by
  obtain ⟨G,rows,total⟩ := scatter_family V.zfc le V.P
  have u : V.model.IsUnionOf V.P H :=
    fun x => ⟨cov.2 x,fun ⟨Y,n,t⟩ => (cov.1 Y n).1 x t⟩
  refine ⟨G,?_,fun x k => ((total V.P u (fun _ g => g) x).mp k).2⟩
  intro i m X h
  apply (r.universal_iff X).mpr
  rw [r.universal_eq]
  rcases rows i X m h with empty|⟨Y,n,s⟩
  · obtain ⟨Y,n,_⟩ := cov.2 V.E ((V.windows.2.1 V.E).mpr
      fun x k => (V.windows.2.2.1 x k).elim)
    refine ⟨fun x k => (empty x k).elim,?_⟩
    intro μ o d a
    have b : V.traceBits X ⊆ V.traceBits Y := by
      rintro _ ⟨x,_,k,_⟩
      exact (empty x k).elim
    exact nonpos_iff_eq_zero.mp ((V.outer_mono μ b).trans
      (((r.outerZero_iff Y).mp (cov.1 Y n)).2 μ o d a).le)
  have l := (r.outerZero_iff Y).mp (cov.1 Y n)
  have e : X = Y := V.extensional.eq_of_same_members _ _ fun x =>
    (s x).trans ⟨And.right,fun g => ⟨l.1 x g,g⟩⟩
  exact e.symm ▸ l

theorem StandardWorld.cover_data (V : StandardWorld.{u})
    (h : V.model.SatisfiesSentence coverWindow) :
    ∃ I K T R, ¬ V.atMost I V.w ∧ ¬ V.atMost K I ∧ V.atMost V.P T ∧
      LabelRows_d V.model K T R ∧
      ∀ H, V.atMost H K → ¬ MeasureCover_d V.pairing V.w V.P H := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,C,E,D,L,A,z,o,d,t,I,F,K,T,R,⟨win,g,p,f,b,_⟩,big,le,rows,exclude⟩ :=
    (coverWindow_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega win.1
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (win.2.1 i).trans (V.windows.2.1 i).symm
  subst P
  have empty : E = V.E := V.extensional.eq_of_empty_l win.2.2.1 V.windows.2.2.1
  subst E
  have book : C = V.C := V.extensional.eq_of_same_members _ _ fun i =>
    ⟨window_transfer V.zfc V.standard win V.windows i,
      window_transfer V.zfc V.standard V.windows win i⟩
  subst C
  let r : Ruler V := ⟨D,L,A,z,o,d,g⟩
  obtain ⟨N,J,l⟩ := collect_ideals V.zfc V.w V.P V.C V.E D L A z o d t
  obtain ⟨H,sz,k⟩ := ordinary_internal_bad V.zfc l b
  have y := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp f⟩
  refine ⟨I,K,T,R,?_,big,le,rows,?_⟩
  · intro small
    have bad := (r.represented y l).1.breaks_iff.mp k
    obtain ⟨X,hx⟩ := KP.exists_union V.kp H
    apply bad.2
    rw [← V.trace_union hx]
    exact ((V.library_null X).mp (CantorMass.countable_union V.zfc V.windows.1 V.windows.2.1
      (CantorMass.trans V.zfc sz small) (fun Y m => (V.library_null _).mpr (bad.1 Y m))
      (fun x => (hx x).mp))).2
  intro A' s c
  obtain ⟨G,each,all⟩ := r.scatter_cover s c
  exact exclude G each all

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
