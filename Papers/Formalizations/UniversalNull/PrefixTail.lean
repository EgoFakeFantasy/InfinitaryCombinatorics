import Formalizations.UniversalNull.Forest
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal

/-! Attach a prefix of arbitrary internal length. All tail coordinates
are moved by ordinal addition in the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Attach_d / attach_m (w n a x y) in M using K₀ :=
  ⟪CantorMass.agree_sat_l(n,a,y) ∧ ∀ i ∈ w, ∀ j, Formula.satisfies_isOrdinalAddition_iff(j,n,i) →
    (j ∈ y ↔ i ∈ x)⟫
set_predicate Slice_d / slice_m (w P n a X Y) in M using K₀ :=
  ⟪∀ y, y ∈ Y ↔ y ∈ P ∧ ∃ x ∈ X, Attach_d(w,n,a,x,y)⟫
end

theoremₛ offset (hw : M.IsOmega w) (hn : M.mem n w) (hj : M.mem j w) (out : ¬ M.mem j n) :
    ∃ i, M.mem i w ∧ plus j n i := by
  have wo := hw.isOrdinal kp
  obtain_dep ⟨v,hv,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hj)
  rcases ZF.ordinalAddition_right_eq_or_mem zf pairs (wo.mem hn) (wo.mem hj) hv with eq | lt
  · exact ⟨j,hj,eq.symm ▸ hv⟩
  obtain_dep ⟨i,hi,ji⟩ := ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hj) hv).mp lt).resolve_left out
  exact ⟨i,wo.transitive j hj i hi,ji⟩

theoremₛ outside (hw : M.IsOmega w) (hn : M.mem n w) (hi : M.mem i w)
    (ji : plus j n i) : ¬ M.mem j n := by
  intro h
  have wo := hw.isOrdinal kp
  exact KP.mem_irrefl_d kp j (ZF.ordinalAddition_left_member_mem_value zf pairs
    (wo.mem hn) (wo.mem hi) h ji)

theoremₛ attach (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w) (a x : M.Domain) :
    ∃ y, M.mem y P ∧ Attach_d pairs w n a x y := by
  obtainₛ y,cut := ⟪j ∈ w | (j ∈ n ∧ j ∈ a) ∨
    ∃ i ∈ w, Formula.satisfies_isOrdinalAddition_iff(j,n,i) ∧ i ∈ x⟫ using pairs
  have wo := hw.isOrdinal kp
  refine ⟨y,(power y).mpr (fun j h => ((cut j).mp h).1),?_,?_⟩
  · intro j hj
    refine ⟨fun ja => (cut j).mpr ⟨wo.transitive n hn j hj,.inl ⟨hj,ja⟩⟩,?_⟩
    intro jy
    rcases ((cut j).mp jy).2 with h | ⟨i,hi,ji,_⟩
    · exact h.2
    exact (outside Z hw hn hi ji hj).elim
  intro i hi j ji
  refine ⟨fun jy => ?_,fun ix => (cut j).mpr
    ⟨ZF.ordinalAddition_mem_omega zf pairs hw hn hi ji,.inr ⟨i,hi,ji,ix⟩⟩⟩
  obtain_dep ⟨k,hk,jk,kx⟩ := ((cut j).mp jy).2.resolve_left (fun h => outside Z hw hn hi ji h.1)
  exact (ZF.ordinalAddition_right_injective zf pairs (wo.mem hn) (wo.mem hk) (wo.mem hi) jk ji) ▸ kx

theoremₛ strip (hw : M.IsOmega w) (power : pow P w) (agree : CantorMass.Agree_d M n a y) :
    ∃ x, M.mem x P ∧ Attach_d pairs w n a x y := by
  obtainₛ x,cut := ⟪i ∈ w | ∃ j ∈ y, Formula.satisfies_isOrdinalAddition_iff(j,n,i)⟫ using pairs
  refine ⟨x,(power x).mpr (fun i h => ((cut i).mp h).1),agree,?_⟩
  intro i hi j ji
  refine ⟨fun jy => (cut i).mpr ⟨hi,j,jy,ji⟩,?_⟩
  intro ix
  obtain_dep ⟨_,k,ky,ki⟩ := (cut i).mp ix
  obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hi)
  exact ((uniq k ki).trans (uniq j ji).symm) ▸ ky

theoremₛ unique (hw : M.IsOmega w) (power : pow P w) (hn : M.mem n w)
    (hy : M.mem y P) (hu : M.mem u P) (first : Attach_d pairs w n a x y)
    (second : Attach_d pairs w n a x u) : y = u := by
  apply Z.1.eq_of_same_members
  intro j
  by_cases hj : M.mem j w
  · by_cases jn : M.mem j n
    · exact (first.1 j jn).symm.trans (second.1 j jn)
    obtain_dep ⟨i,hi,ji⟩ := offset Z hw hn hj jn
    exact (first.2 i hi j ji).trans (second.2 i hi j ji).symm
  exact ⟨fun h => (hj ((power y).mp hy j h)).elim,fun h => (hj ((power u).mp hu j h)).elim⟩

theoremₛ injective (hw : M.IsOmega w) (power : pow P w)
    (hx : M.mem x P) (hu : M.mem u P) (first : Attach_d pairs w n a x y)
    (second : Attach_d pairs w n a u y) : x = u := by
  apply Z.1.eq_of_same_members
  intro i
  by_cases hi : M.mem i w
  · obtain_dep ⟨j,ji,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hi)
    exact (first.2 i hi j ji).symm.trans (second.2 i hi j ji)
  exact ⟨fun h => (hi ((power x).mp hx i h)).elim,fun h => (hi ((power u).mp hu i h)).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
