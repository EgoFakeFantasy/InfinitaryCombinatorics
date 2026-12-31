import Formalizations.CHBracket.TransferTests

/-!
# A finite family of dense requirements in an internal partial order
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
namespace Packing
open Transfer
variable {k B R L N E I D W A H Y X U V Z₀ F G C K J O T Q P M
  p q r s x y z i j a b c t u v n m f g h l e α β γ δ : S.Domain}

set_predicate Common_d / packCommon_m (B R A N J p Y) in S :=
  ⟪Y ⊆ N → ∃ q ∈ B, q ∈ A ∧ rd_entry0_sat_l(q,p,R) ∧
     ∀ x ∈ Y, rd_entry0_sat_l(x,q,J)⟫

include Z

theoremₛ common (hw : S.IsOmega w) (fin : Finite_d pairs w N)
    (pos : Poset_d (S := S) B R) (sub : S.MemberSubset A B) (h : S.mem p A)
    (dense : ∀ x, S.mem x N → ∀ a, S.mem a A → Rd_entry_d a p R →
      ∃ b, S.mem b A ∧ Rd_entry_d b a R ∧ Rd_entry_d x b J)
    (down : ∀ x, S.mem x N → ∀ a b, S.mem a A → S.mem b A → Rd_entry_d b a R →
      Rd_entry_d x a J → Rd_entry_d x b J) :
    ∃ q, S.mem q A ∧ Rd_entry_d q p R ∧ ∀ x, S.mem x N → Rd_entry_d x q J := by
  let ρ := ((((((Definable.nilEnv B).push B).push R).push A).push N).push J).push p
  let φ : UnarySchema 6 := {
    code := closedₛ packCommon_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read Y : φ.denote ρ Y ↔ Common_d (S := S) B R A N J p Y :=
    readₛ packCommon_sat_l Z.1 (ρ.push Y) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  suffices φ.denote ρ N by
    obtain ⟨q,_,m⟩ := (read _).mp this (fun _ v => v)
    exact ⟨q,m⟩
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ N fin
  · intro O a
    exact (read _).mpr (fun _ =>
      ⟨p,sub _ h,h,pos.1 _ (sub _ h),fun _ b' => (a _ b').elim⟩)
  intro X x Y _ ih add
  refine (read _).mpr (fun s => ?_)
  have a : S.MemberSubset X N := fun _ m => s _ ((add _).mpr (.inl m))
  obtain ⟨q,k,m,e,u⟩ := (read _).mp ih a
  obtain ⟨r,i,j,l⟩ := dense x (s _ ((add _).mpr (.inr rfl))) q m e
  refine ⟨r,sub _ i,i,pos.2.1 _ (sub _ i) _ k _ (sub _ h) j e,?_⟩
  intro y v
  rcases (add _).mp v with z | rfl
  · exact down y (a _ z) _ _ m i j (u _ z)
  exact l

theoremₛ highest (hw : S.IsOmega w) (fin : Finite_d pairs w N)
    (f : Fn0_d N J I) (s : S.MemberSubset A N)
    (o : S.IsOrdinal k) (top : ∀ i, S.mem i J → i = k ∨ S.mem i k)
    (ne : ∃ x, S.mem x A) :
    ∃ x i, S.mem x A ∧ Rd_entry_d x i I ∧
      ∀ y j, S.mem y A → Rd_entry_d y j I → S.mem i j → False := by
  obtain ⟨F,v⟩ := ZF.exists_restriction zf pairs I A
  have f' := v.isSetFunctionFromTo (fn0_function_l kp f) s
  obtain ⟨V,t⟩ := ZF.exists_range_of_setFunction zf pairs f'.1 f'.2.1
  have a : S.IsSetFunctionFromTo pairs F A V := by
    refine ⟨f'.1,f'.2.1,fun x h => ?_⟩
    obtain ⟨y,_,e⟩ := f'.2.2 _ h
    exact ⟨y,(t _).mpr ⟨_,e⟩,e⟩
  have d := ZF.finite_image_l pairs zf hw (ZF.finite_subset_l pairs zf fin s) a (by
    intro y h
    obtain ⟨x,l⟩ := (t _).mp h
    exact ⟨x,f'.input_mem_of_pairMember l,l⟩)
  obtain ⟨b,u⟩ := KP.exists_successor kp k
  have ob := KP.successor_isOrdinal kp o u
  have into : S.MemberSubset V b := by
    intro i m
    obtain ⟨x,g⟩ := (t i).mp m
    rcases top i (f'.output_mem_of_pairMember g) with rfl|n
    · exact u.predecessor_mem
    exact ob.transitive _ u.predecessor_mem _ n
  obtain ⟨i,p,q⟩ := ZF.finite_max_l pairs zf hw ob d into (by
    obtain ⟨x,m⟩ := ne
    obtain ⟨y,n,_⟩ := a.2.2 x m
    exact ⟨y,n⟩)
  obtain ⟨x,h⟩ := (t _).mp p
  obtain ⟨m,n⟩ := (v.2 _ _).mp h
  refine ⟨x,i,m,n,fun y j e l ij => ?_⟩
  rcases q j ((t j).mpr ⟨y,(v.2 _ _).mpr ⟨e,l⟩⟩) with z|rfl
  · exact KP.mem_irrefl_d kp i ((ob.mem (into _ p)).transitive _ z _ ij)
  exact KP.mem_irrefl_d kp _ ij

end Packing
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
