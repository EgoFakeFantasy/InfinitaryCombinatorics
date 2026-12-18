import DenseMinima

/-! Transporting infinite sets into an arbitrary cone below B. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Cone
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q : M.Domain}

/-- An increasing enumeration of the prescribed infinite condition. -/
def Listing (I : kpair_convention_l.Interpretation M) (w B f : M.Domain) : Prop :=
  InfiniteReal_d M w B ∧ M.IsSetBijectionFromTo I f w B ∧
    ∀ i j x y, M.mem i j → Entry_d M i x f → Entry_d M j y f → M.mem x y

theoremₛ infinite (hw : M.IsOmega w) : Sp_inf_d pairs w X ↔ InfiniteReal_d M w X :=
  ⟨fun h => ⟨h.1,(Characteristics.infinite_iff Z hw h.1).mp h.2⟩,
   fun h => ⟨h.1,(Characteristics.infinite_iff Z hw h.1).mpr h.2⟩⟩

theoremₛ listing (hw : M.IsOmega w) (big : Sp_inf_d pairs w B) :
    ∃ f, Listing pairs w B f := by
  obtain_dep ⟨f,bij,inc⟩ := sp_increasing_enum_l pairs zf hw big.1 big.2
  exact ⟨f,(infinite Z hw).mp big,bij,inc⟩

/-- Order reflection lets us pass from a tall image digit to a
large index without any assumption on external natural numbers. -/
theoremₛ before (hw : M.IsOmega w) (seq : Listing pairs w B f)
    (ia : Entry_d M i a f) (jb : Entry_d M j b f) (lt : M.mem a b) : M.mem i j := by
  have fn := seq.2.1.1.1
  rcases (hw.isOrdinal kp).wellOrder.linear.compare i (fn.input_mem_of_pairMember ia)
      j (fn.input_mem_of_pairMember jb) with eq | h | h
  · have same := Z.1.eq_of_same_members i j eq
    subst j
    exact (KP.mem_irrefl_d kp b (fn.1.2 i a b ia jb ▸ lt)).elim
  · exact h
  have bo := (hw.isOrdinal kp).mem (seq.1.1 b (fn.output_mem_of_pairMember jb))
  exact (KP.mem_irrefl_d kp b (bo.transitive a lt b (seq.2.2 j i b a h jb ia))).elim

variable (M : Structure.{u}) in
set_predicate Range_d / range_m (f X U) in M :=
  ⟪∀ y, y ∈ U ↔ ∃ i ∈ X, entry_sat_l(i,y,f)⟫

theoremₛ infinite_image (hw : M.IsOmega w) (seq : Listing pairs w B f)
    (inf : InfiniteReal_d M w X) :
    ∃ U, M.MemberSubset U B ∧ Sp_inf_d pairs w U ∧ Range_d M f X U := by
  obtainₛ U,mem := ⟪y ∈ B | ∃ i ∈ X, entry_sat_l(i,y,f)⟫
  have sub : M.MemberSubset U B := fun y h => ((mem y).mp h).1
  have law : Range_d M f X U := by
    intro y
    refine (mem y).trans ⟨And.right,?_⟩
    rintro ⟨i,hx,iy⟩
    exact ⟨seq.2.1.1.1.output_mem_of_pairMember iy,i,hx,iy⟩
  refine ⟨U,sub,(infinite Z hw).mpr ⟨fun y h => seq.1.1 y (sub y h),?_⟩,law⟩
  intro n hn
  obtain_dep ⟨a,ha,na⟩ := seq.1.2 n hn
  obtain_dep ⟨i,hi,ia⟩ := seq.2.1.2 a ha
  obtain_dep ⟨j,hj,ij⟩ := inf.2 i hi
  obtain_dep ⟨b,hb,jb⟩ := seq.2.1.1.1.2.2 j (inf.1 j hj)
  exact ⟨b,(law b).mpr ⟨j,hj,jb⟩,
    ((hw.isOrdinal kp).mem (seq.1.1 b hb)).transitive a (seq.2.2 i j a b ij ia jb) n na⟩

end Characteristics.Cone
end InfinitaryCombinatorics.CountableSupport
