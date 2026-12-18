import TowerAlong

/-! An internal enumeration of a disjoint sum of finite sets over ω. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

section
variable (M : Structure.{u})
set_predicate Cell_d / cell_m (D n x) in M :=
  ⟪∃ A, entry_sat_l(n,A,D) ∧ x ∈ A⟫

set_predicate Tag_d / tag_m (D E k n x) in M :=
  ⟪Cell_d(D,n,x) ∧ ∃ z, kpair_sat_l(z,n,x) ∧ entry_sat_l(z,k,E)⟫
end

def Fibres (I : kpair_convention_l.Interpretation M) (w D : M.Domain) : Prop :=
  (M.IsSetFunction I D ∧ M.IsDomainOf I w D) ∧ ∀ n A, Entry_d M n A D → Finite_d I w A

/-- The two finiteness conditions let us move exceptions in either direction. -/
structure Coding (I : kpair_convention_l.Interpretation M) (w D E : M.Domain) : Prop where
  total : ∀ n x, Cell_d M D n x → ∃ k, M.mem k w ∧ Tag_d M D E k n x
  unique : ∀ k n m x y, Tag_d M D E k n x → Tag_d M D E k m y → n = m ∧ x = y
  proj : ∀ A, Finite_d I w A → ∃ B, Finite_d I w B ∧
    ∀ k n x, M.mem k A → Tag_d M D E k n x → M.mem n B
  thin : ∀ B, Finite_d I w B → ∃ A, Finite_d I w A ∧
    ∀ k n x, M.mem n B → Tag_d M D E k n x → M.mem k A

theoremₛ coding (hw : M.IsOmega w) (spaces : Fibres pairs w D) :
    ∃ E, Coding pairs w D E := by
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs spaces.1.1 spaces.1.2
  obtainₛ U,un := ⟪⋃R⟫
  obtainₛ W,box := ⟪w × U⟫ using pairs
  have count := ZFC.countable_union_l pairs Z hw
    (small_range Z (hw.isOrdinal kp) (self_card Z w) spaces.1.1 spaces.1.2 ran) un (by
      intro A ha
      obtain_dep ⟨n,na⟩ := (ran A).mp ha
      exact ZF.finite_countable_l pairs zf hw (spaces.2 n A na))
  obtain_dep ⟨E,fn,inj⟩ := ZF.countable_product_l pairs zf hw (self_card Z w) count box
  have unique k n m x y (a : Tag_d M D E k n x) (b : Tag_d M D E k m y) : n = m ∧ x = y := by
    obtain_dep ⟨_,z,r,zk⟩ := a
    obtain_dep ⟨_,z',r',zk'⟩ := b
    have eq := inj z z' k zk zk'
    subst z'
    exact kpair_injective_l M r r'
  refine ⟨E,?_,unique,?_,?_⟩
  · rintro n x ⟨A,na,xa⟩
    obtain_dep ⟨z,r⟩ := (pairs).total n x
    obtain_dep ⟨k,hk,zk⟩ := fn.2.2 z ((box z).mpr ⟨n,(spaces.1.2 n).mpr ⟨A,na⟩,
      x,(un x).mpr ⟨A,(ran A).mpr ⟨n,na⟩,xa⟩,r⟩)
    exact ⟨k,hk,⟨A,na,xa⟩,z,r,zk⟩
  · intro A fa
    obtainₛ C,cut := ⟪k ∈ A | ∃ n x, tag_sat_l(D,E,k,n,x)⟫
    obtainₛ f,ff,read := ⟪k ∈ C ↦ n ∈ w | ∃ x, tag_sat_l(D,E,k,n,x)⟫ using pairs
    case unique =>
      rintro k _ n m ⟨x,a⟩ ⟨y,b⟩
      exact (unique k n m x y a b).1
    case bound =>
      rintro k n _ ⟨x,⟨V,nv,_⟩,_⟩
      exact (spaces.1.2 n).mpr ⟨V,nv⟩
    obtainₛ B,rb := ⟪ranₛ(f)⟫
    have fc := ZF.finite_subset_l pairs zf fa (show M.MemberSubset C A from fun k hk => ((cut k).mp hk).1)
    exact ⟨B,finite_range Z hw fc ⟨ff.1,ff.2.1⟩ rb,fun k n x hk t =>
      (rb n).mpr ⟨k,(read k n).mpr ⟨(cut k).mpr ⟨hk,n,x,t⟩,x,t⟩⟩⟩
  intro B fb
  obtainₛ C,cut := ⟪n ∈ B | n ∈ w⟫
  have fc := ZF.finite_subset_l pairs zf fb (show M.MemberSubset C B from fun n hn => ((cut n).mp hn).1)
  obtainₛ F,fr := ⟪D ↾ C⟫ using pairs
  have sf : seq F C := ⟨fr.isSetFunction spaces.1.1,
    fr.isDomainOf spaces.1.2 (fun n hn => ((cut n).mp hn).2)⟩
  obtain_dep ⟨L,rl⟩ := ZF.exists_range_of_setFunction zf pairs sf.1 sf.2
  obtainₛ V,uv := ⟪⋃L⟫
  have fv := ZF.finite_union_family_l pairs zf hw (finite_range Z hw fc sf rl) (by
    intro T ht
    obtain_dep ⟨n,nt⟩ := (rl T).mp ht
    exact spaces.2 n T ((fr.2 n T).mp nt).2) uv
  obtainₛ Y,by' := ⟪C × V⟫ using pairs
  have fy := ZF.finite_product_l pairs zf hw fc fv by'
  have sub : M.MemberSubset Y W := by
    intro z hz
    obtain_dep ⟨n,hn,x,hx,r⟩ := (by' z).mp hz
    obtain_dep ⟨T,ht,xt⟩ := (uv x).mp hx
    obtain_dep ⟨m,mt⟩ := (rl T).mp ht
    exact (box z).mpr ⟨n,((cut n).mp hn).2,x,
      (un x).mpr ⟨T,(ran T).mpr ⟨m,((fr.2 m T).mp mt).2⟩,xt⟩,r⟩
  obtainₛ G,gr := ⟪E ↾ Y⟫ using pairs
  have fg := gr.isSetFunctionFromTo fn sub
  obtainₛ A,ra := ⟪ranₛ(G)⟫ via fg
  refine ⟨A,finite_range Z hw fy ⟨fg.1,fg.2.1⟩ ra,?_⟩
  rintro k n x hn ⟨⟨T,nt,xt⟩,z,r,zk⟩
  have nc := (cut n).mpr ⟨hn,(spaces.1.2 n).mpr ⟨T,nt⟩⟩
  exact (ra k).mpr ⟨z,(gr.2 z k).mpr ⟨(by' z).mpr ⟨n,nc,x,
    (uv x).mpr ⟨T,(rl T).mpr ⟨n,(fr.2 n T).mpr ⟨nc,nt⟩⟩,xt⟩,r⟩,zk⟩⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
