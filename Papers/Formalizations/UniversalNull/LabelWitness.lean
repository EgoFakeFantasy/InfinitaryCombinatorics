import Formalizations.UniversalNull.LabelSize
import Formalizations.UniversalNull.FinalFamilies
import Formalizations.UniversalNull.SetForcing

/-! The additional first-order assertion records countable lists on
the actual index of the ordinary counterexample. Only this extra
assertion uses a cardinal assumption about the ground labels. -/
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

variable (M : Structure.{u}) in
set_predicate ListedWindow_d / listedWindow_m () bound in M :=
  ⟪∃ w P C E D L A z o d t I F R, StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F) ∧
    LabelRows_d(w,I,R)⟫

def listedWindow : Sentence := ⟨listedWindow_m,listedWindow_m_freeClosed⟩

theorem IndexedSeparation.rows_top {B : Type u} [CompleteBooleanAlgebra B] {J : Type}
    (h : IndexedSeparation B J) (a : #J ≤ ℵ₁) :
    Boolean.sentence B listedWindow = ⊤ := by
  obtain ⟨g,r⟩ := countable_rows a
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨F,s⟩ := h.witness U
  exact (listedWindow_sat_l U.model U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,_,s,Viewer.label_rows U r⟩

theorem set_rows_top (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Boolean.sentence SetAlgebra listedWindow = ⊤ :=
  set_indexed.rows_top (by rw [mk_set_nat,ch])

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
