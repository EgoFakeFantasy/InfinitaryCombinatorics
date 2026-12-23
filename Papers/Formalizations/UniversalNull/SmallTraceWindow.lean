import Formalizations.UniversalNull.SpectrumProduct

/-! An arbitrary intersection of two unions, one indexed by the
smaller labels and one by the larger labels. The individual sets in
the smaller family need only be Haar null. -/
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


variable {B : Type} [CompleteBooleanAlgebra B]

def Viewer.haarRows (U : Viewer B) (J : Type) (F : U.model.Domain) :=
  ∀ i, U.model.mem i (U.proj (labelsName B J)) → U.haarRow F i

theorem haarRows_visible (J : Type) (F : Name B) :
    Visible (fun U => U.haarRows J (U.proj F)) := by
  unfold Viewer.haarRows
  apply Visible.all
  intro i
  exact (Visible.rel i _).imp (haarRow_visible F i)

theorem haarRows_value (J : Type) (F : Name B) (v : B) :
    Under v (fun U => U.haarRows J (U.proj F)) ↔
      ∀ j, (familyRows J F j).NullAt (WindowBound.constant B cantorHaar) v := by
  unfold Viewer.haarRows labelsName
  rw [under_packet (letter B : J → Name B) (R := fun U i => U.haarRow (U.proj F) i)
    (haarRow_visible F)]
  exact forall_congr' fun j => (under_congr (fun U => U.haar_iff F (letter B j))).trans
    (haar_outer_value _ _)

theorem RealFamily.intersection_eq (X Y : RealFamily B) (U : Viewer B)
    {Z : U.model.Domain} (h : ∀ x, U.model.mem x Z ↔
      U.model.mem x (U.proj X.archive) ∧ U.model.mem x (U.proj Y.archive)) :
    Z = U.proj (X.intersect Y).archive := by
  apply U.extensional.eq_of_same_members
  intro x
  rw [h]
  by_cases p : U.model.mem x (U.proj (powerName B))
  · obtain ⟨z,rfl⟩ := U.all_bitSets p
    rw [X.archive_point,Y.archive_point,RealFamily.archive_point]
    exact (U.inf _ _).symm
  exact iff_of_false (fun r => p (X.archive_sub U _ r.1))
    (fun r => p ((X.intersect Y).archive_sub U _ r))

theorem spectrum_intersection {X : Set ℕ → RealFamily SpectrumAlgebra}
    {Y : CoverIndex → RealFamily SpectrumAlgebra} {v : SpectrumAlgebra}
    (m : ∀ i, (X i).NullAt (WindowBound.constant SpectrumAlgebra cantorHaar) v)
    (k : ∀ j, (Y j).CutNull v) :
    ((RealFamily.union X).intersect (RealFamily.union Y)).NullAt
      (WindowBound.constant SpectrumAlgebra cantorHaar) v := by
  let Z i := (X i).intersect (RealFamily.union Y)
  have e : RealFamily.union Z = (RealFamily.union X).intersect (RealFamily.union Y) := by
    apply RealFamily.extensional
    intro w
    change (⨆ i, (X i).val w ⊓ (RealFamily.union Y).val w) =
      (⨆ i, (X i).val w) ⊓ (RealFamily.union Y).val w
    rw [iSup_inf_eq]
  have l (i) : (Z i).NullAt (WindowBound.constant SpectrumAlgebra cantorHaar) v := by
    obtain ⟨H,b,d⟩ := m i
    exact ⟨H,b,fun w => (inf_le_inf_left _ inf_le_left).trans (d w)⟩
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  have h := spectrum_uniform.covered (X := Z) (Y := Y) small_side_size large_side_size le_rfl
    (CutTable.fixed_valid SpectrumAlgebra cantorHaar)
    (by rw [CutTable.fixed_bounds]; exact l) k
    (by rw [e]; exact fun _ => inf_le_right.trans inf_le_right)
  rwa [e,CutTable.fixed_bounds] at h

theorem spectrum_intersection_internal (U : Viewer SpectrumAlgebra)
    (F G : U.model.Domain) (a : U.haarRows (Set ℕ) F) (b : U.allRows CoverIndex G)
    {X Y Z : U.model.Domain}
    (x : TotalSet_d U.model (U.proj (powerName SpectrumAlgebra))
      (U.proj (labelsName SpectrumAlgebra (Set ℕ))) F X)
    (y : TotalSet_d U.model (U.proj (powerName SpectrumAlgebra))
      (U.proj (labelsName SpectrumAlgebra CoverIndex)) G Y)
    (z : ∀ w, U.model.mem w Z ↔ U.model.mem w X ∧ U.model.mem w Y) :
    U.outer (U.proj (haarName SpectrumAlgebra)) Z := by
  obtain ⟨F,rfl⟩ := U.onto F
  obtain ⟨G,rfl⟩ := U.onto G
  rw [U.total_eq _ _ x,U.total_eq _ _ y] at z
  rw [RealFamily.intersection_eq _ _ U z]
  let P (V : Viewer SpectrumAlgebra) :=
    V.haarRows (Set ℕ) (V.proj F) ∧ V.allRows CoverIndex (V.proj G)
  have g : Visible P := (haarRows_visible _ F).conj (allRows_visible _ G)
  have d := g.under.mpr (le_refl (valOf P))
  exact (haar_outer_value _ _).mpr (spectrum_intersection
    ((haarRows_value _ F _).mp (fun V r => (d V r).1))
    ((rows_value _ G _).mp (fun V r => (d V r).2))) U ((g.read U).mpr ⟨a,b⟩)

section
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate SliceTest_d / sliceTest_m (w P C E D L A z o d t I K) in M :=
  ⟪∀ F G, (∀ i ∈ I, ∀ X, FiberSet_d(P,F,i,X) → Outer_d(w,P,C,E,D,d,t,X)) →
    UniversalRows_d(w,P,C,E,D,L,A,z,o,d,K,G) →
    ∀ X Y Z, TotalSet_d(P,I,F,X) → TotalSet_d(P,K,G,Y) →
    (∀ x, x ∈ Z ↔ x ∈ X ∧ x ∈ Y) → Outer_d(w,P,C,E,D,d,t,Z)⟫

set_predicate SliceWindow_d / sliceWindow_m () bound in M using J :=
  ⟪∃ w P C E D L A z o d t I F K,
    StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(K,I) ∧
    SliceTest_d(w,P,C,E,D,L,A,z,o,d,t,I,K)⟫
end

def sliceWindow : Sentence := ⟨sliceWindow_m,sliceWindow_m_freeClosed⟩

theorem spectrum_slice_top : Boolean.sentence SpectrumAlgebra sliceWindow = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨F,d⟩ := spectrum_indexed.witness U
  exact (sliceWindow_sat_l (Viewer.modelPair U) U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,_,d,spectrum_no_listing.internal U,
      fun L M a b _ _ _ => spectrum_intersection_internal U L M a b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
