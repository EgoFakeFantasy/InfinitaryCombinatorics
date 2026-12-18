import FiniteMass

/-! Finite cancellation and tagged estimates for unions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

theoremₛ divide (hw : M.IsOmega w) (fa : fin A) (fi : fin I) (hi : M.mem i I)
    (ia : prod X I A) (ib : prod Y I B) (le : card X Y) : card A B := by
  rcases total Z A B with done | ⟨f,hf⟩
  · exact done
  obtainₛ E,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset E A := by
    intro x hx
    obtain_dep ⟨y,yx⟩ := (ran x).mp hx
    exact hf.1.output_mem_of_pairMember yx
  have bij : M.IsSetBijectionFromTo pairs f B E := by
    refine ⟨⟨⟨hf.1.1,hf.1.2.1,?_⟩,hf.2⟩,?_⟩
    · intro y hy
      obtain_dep ⟨x,_,yx⟩ := hf.1.2.2 y hy
      exact ⟨x,(ran x).mpr ⟨y,yx⟩,yx⟩
    intro x hx
    obtain_dep ⟨y,yx⟩ := (ran x).mp hx
    exact ⟨y,hf.1.input_mem_of_pairMember yx,yx⟩
  obtainₛ W,ie := ⟪I × E⟫ using pairs
  have sub' : M.MemberSubset W X := by
    intro v hv
    obtain_dep ⟨j,hj,e,he,code⟩ := (ie v).mp hv
    exact (ia v).mpr ⟨j,hj,e,sub e he,code⟩
  have full := exhaust Z hw (ZF.finite_product_l pairs zf hw fi fa ia) sub'
    (trans Z le (product Z ib ie (refl Z I) ⟨f,bij.1⟩))
  obtain_dep ⟨g,hg⟩ := (show M.Equinumerous pairs B E from ⟨f,bij⟩).symm zf pairs
  refine trans Z (inc Z ?_) ⟨g,hg.1⟩
  intro a ha
  obtain_dep ⟨v,iv⟩ := (pairs).total i a
  obtain_dep ⟨j,_,e,he,code⟩ := (ie v).mp (full v ((ia v).mpr ⟨i,hi,a,ha,iv⟩))
  exact (kpair_injective_l M code iv).2 ▸ he

theoremₛ divide_right (hw : M.IsOmega w) (fa : fin A) (fi : fin I) (hi : M.mem i I)
    (ai : prod X A I) (bi : prod Y B I) (le : card X Y) : card A B := by
  obtainₛ U,ia := ⟪I × A⟫ using pairs
  obtainₛ V,ib := ⟪I × B⟫ using pairs
  exact divide Z hw fa fi hi ia ib (trans Z (swap Z ia ai) (trans Z le (swap Z bi ib)))

/-- A finite union of two sets fits into two copies of the larger
one. The spare tag can be one extra bit of a finite pattern. -/
theoremₛ double {a b} (ha : M.mem a I) (hb : M.mem b I) (ne : a ≠ b)
    (cover : ∀ x, M.mem x C → M.mem x A ∨ M.mem x B)
    (ab : card A B) (prod' : prod X I B) : card C X := by
  obtain_dep ⟨f,hf⟩ := ab
  obtainₛ g,fg,edge := ⟪x ∈ C ↦ v ∈ X | (x ∈ B ∧ kpair_sat_l(v,b,x)) ∨
    (x ∉ B ∧ ∃ y, entry_sat_l(x,y,f) ∧ kpair_sat_l(v,a,y))⟫ using pairs
  case total =>
    intro x hx
    by_cases h : M.mem x B
    · obtain_dep ⟨v,hv⟩ := (pairs).total b x
      exact ⟨v,.inl ⟨h,hv⟩⟩
    obtain_dep ⟨y,_,xy⟩ := hf.1.2.2 x ((cover x hx).resolve_right h)
    obtain_dep ⟨v,hv⟩ := (pairs).total a y
    exact ⟨v,.inr ⟨h,y,xy,hv⟩⟩
  case unique =>
    rintro x _ u v (⟨h,p⟩ | ⟨h,y,xy,p⟩) (⟨k,q⟩ | ⟨k,z,xz,q⟩)
    · exact kpair_unique_l M Z.1 p q
    · exact (k h).elim
    · exact (h k).elim
    have eq := hf.1.1.2 x y z xy xz
    subst z
    exact kpair_unique_l M Z.1 p q
  case bound =>
    rintro x v _ (⟨h,p⟩ | ⟨_,y,xy,p⟩)
    · exact (prod' v).mpr ⟨b,hb,x,h,p⟩
    exact (prod' v).mpr ⟨a,ha,y,hf.1.output_mem_of_pairMember xy,p⟩
  refine ⟨g,fg,?_⟩
  intro x y v xv yv
  rcases ((edge x v).mp xv).2 with ⟨_,p⟩ | ⟨_,i,xi,p⟩ <;>
    rcases ((edge y v).mp yv).2 with ⟨_,q⟩ | ⟨_,j,yj,q⟩
  · exact (kpair_injective_l M p q).2
  · exact (ne (kpair_injective_l M q p).1).elim
  · exact (ne (kpair_injective_l M p q).1).elim
  exact hf.2 x y i xi ((kpair_injective_l M q p).2 ▸ yj)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
