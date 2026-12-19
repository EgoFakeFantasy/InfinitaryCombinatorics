import FineParameter
import YesMetaZFC.SetTheory.CountableClub
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! # Countable chains in the ground

Use the upstream dependent choice theorem and induction in the
model's ω. The resulting directed set is small in the same model,
even when its natural numbers are externally nonstandard. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

theoremₛ range_small (H : M.Models ZFC)
    (fn : M.IsSetFunctionFromTo (pairs (ZFC.models_zf_l H)) f X Y)
    (ran : M.IsRangeOf (pairs (ZFC.models_zf_l H)) D f) :
    M.CardinalLessOrEqual (pairs (ZFC.models_zf_l H)) D X := by
  let I := pairs (ZFC.models_zf_l H)
  have into : M.IsSetFunctionFromTo I f X D := ⟨fn.1,fn.2.1,fun x hx => by
    obtain ⟨y,_,xy⟩ := fn.2.2 x hx
    exact ⟨y,(ran y).mpr ⟨x,xy⟩,xy⟩⟩
  exact ZFC.surjection_bound_l I H into fun y hy =>
    ((ran y).mp hy).imp fun _ h => ⟨fn.input_mem_of_pairMember h,h⟩

theoremₛ chain_range (Z : M.Models ZF) (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo (pairs Z) f ω X) (ran : M.IsRangeOf (pairs Z) D f)
    (step : ∀ i j A B, M.SuccessorOf j i → Rd_entry_d i A f → Rd_entry_d j B f →
      M.MemberSubset A B) : Directed_d D := by
  have mono : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ A B,
      Rd_entry_d i A f → Rd_entry_d j B f → M.MemberSubset A B := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ A B,
      Rd_entry_d i A f → Rd_entry_d j B f → M.MemberSubset A B)
    · obtainₛ T, read := ⟪j ∈ ω | ∀ i ∈ j, ∀ A B,
        rd_entry0_sat_l(i,A,f) → rd_entry0_sat_l(j,B,f) → Incl_d(A,B)⟫
      exact ⟨T,read⟩
    · exact fun e he i ie => (he i ie).elim
    · intro j jw ih k succ i ik A B ia kb
      obtain ⟨Y,_,jy⟩ := fn.2.2 _ jw
      rcases (succ i).mp ik with ij|eq
      · exact sub_comp (ih _ ij _ _ ia jy) (step _ _ _ _ succ jy kb)
      obtain rfl := Z.1.eq_of_same_members _ _ eq
      exact step _ _ _ _ succ ia kb
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨A,_,za⟩ := fn.2.2 _ zw
  refine ⟨⟨A,(ran _).mpr ⟨z,za⟩⟩,?_⟩
  intro Y yd T td
  obtain ⟨i,iy⟩ := (ran Y).mp yd
  obtain ⟨j,jt⟩ := (ran T).mp td
  have iw := fn.input_mem_of_pairMember iy
  have jw := fn.input_mem_of_pairMember jt
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw jw with eq|ij|ji
  · subst j
    obtain rfl := fn.1.2 i Y T iy jt
    exact ⟨Y,yd,sub_id _,sub_id _⟩
  · exact ⟨T,td,mono j jw i ij Y T iy jt,sub_id _⟩
  · exact ⟨Y,yd,sub_id _,mono i iw j ji T Y jt iy⟩

theoremₛ countable_chain (H : M.Models ZFC) (hw : M.IsOmega ω) (ax : M.mem a X)
    (next : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Rd_entry_d x y R)
    (mono : ∀ x y, Rd_entry_d x y R → M.MemberSubset x y) :
    ∃ D, M.mem a D ∧ M.MemberSubset D X ∧ Directed_d D ∧
      M.CardinalLessOrEqual (pairs (ZFC.models_zf_l H)) D ω ∧
      ∀ x, M.mem x D → ∃ y, M.mem y D ∧ Rd_entry_d x y R := by
  let Z := ZFC.models_zf_l H
  let I := pairs Z
  obtain ⟨f,fn,zero,step⟩ := ZFC.dependent_choice_l I H hw ax (R := R) next
  obtainₛ D, ran := ⟪ranₛ(f)⟫ using I
  obtain ⟨o,oe,_⟩ := hw.1.1
  have dir := chain_range Z hw fn ran fun i j A B h p q => mono _ _ (step i j A B h p q)
  refine ⟨D,(ran a).mpr ⟨o,zero o oe⟩,?_,dir,range_small H fn ran,?_⟩
  · intro x xd
    obtain ⟨_,e⟩ := (ran _).mp xd
    exact fn.output_mem_of_pairMember e
  · intro x xd
    obtain ⟨i,ix⟩ := (ran _).mp xd
    obtain ⟨j,ji,jw⟩ := hw.1.2 i (fn.input_mem_of_pairMember ix)
    obtain ⟨y,_,jy⟩ := fn.2.2 _ jw
    exact ⟨y,(ran _).mpr ⟨j,jy⟩,step _ _ _ _ ji ix jy⟩

theoremₛ small_image (H : M.Models ZFC) (Z : M.Models ZF)
    (small : M.CardinalLessOrEqual (pairs Z) X ω)
    (fn : M.IsSetFunctionFromTo (pairs Z) f X Y) (ran : M.IsRangeOf (pairs Z) D f) :
    M.CardinalLessOrEqual (pairs Z) D ω := by
  obtain ⟨_,g⟩ := range_small H fn ran
  obtain ⟨_,k⟩ := small
  exact ZF.exists_compositionInjection Z (pairs Z) g k

end InfinitaryCombinatorics.Jensen.Fine
