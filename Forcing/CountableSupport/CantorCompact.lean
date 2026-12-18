import CantorCoding

/-! Compactness of the powerset presentation from YesMetaZFC's Cantor compactness theorem. -/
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
local_alias "pow" => M.IsPowerSetOf

open YesMetaZFC.SetTheory.Descriptive

include Z in
/-- Transfer the internal finite-subcover theorem through the
characteristic map. The finite subfamily is a set in the same model. -/
theoremₛ compact (hw : M.IsOmega w) (power : pow P w)
    (op : ∀ X, M.mem X I → Open_d M w P X)
    (cover : ∀ x, M.mem x P → ∃ X, M.mem X I ∧ M.mem x X) :
    ∃ J, fin J ∧ M.MemberSubset J I ∧ ∀ x, M.mem x P → ∃ X, M.mem X J ∧ M.mem x X := by
  obtain_dep ⟨v,D,_,C,_,S,_,τ,hv,two,sp,_,_,seq,_,_,_,_,top⟩ := baire_cantor_l pairs zf
  have eq := Structure.IsOmega.eq_l Z.1 hv.1 hw
  subst v
  have comp := cantor_compact_l pairs zf hw two sp seq top
  obtain_dep ⟨a,b,ne,alphabet⟩ := ds_two_l Z.1 two
  obtainₛ T,pc := ⟪𝒫(C)⟫
  obtainₛ A,all := ⟪Y ∈ T | ∃ X ∈ I, pull_sat_l(C,w,a,X,Y)⟫
  obtain_dep ⟨B,fb,ba,subcover⟩ := comp A (by
    intro Y hy
    obtain_dep ⟨_,X,hx,pull⟩ := (all Y).mp hy
    exact (top Y).mpr (pull_open Z hw power sp seq (op X hx) pull)) (by
    intro f hf
    obtain_dep ⟨x,hx,fx⟩ := mark Z power a f
    obtain_dep ⟨X,hX,xX⟩ := cover x hx
    obtainₛ Y,pull := ⟪g ∈ C | ∃ y ∈ X, marked_sat_l(w,a,g,y)⟫
    exact ⟨Y,(all Y).mpr ⟨(pc Y).mpr (fun g hg => ((pull g).mp hg).1),X,hX,pull⟩,
      (pull f).mpr ⟨hf,x,xX,fx⟩⟩)
  obtainₛ F,fn,edge := ⟪Y ∈ B ↦ X ∈ I | X ∈ I ∧ pull_sat_l(C,w,a,X,Y)⟫ using pairs
  case total => exact fun Y hy => ((all Y).mp (ba Y hy)).2
  case unique =>
    rintro Y _ X V ⟨hx,p⟩ ⟨hv,q⟩
    apply Z.1.eq_of_same_members
    intro x
    by_cases h : M.mem x P
    · obtain_dep ⟨f,hf,fx⟩ := code Z alphabet ne sp ((power x).mp h)
      exact (pull_mem Z p hf fx).symm.trans (pull_mem Z q hf fx)
    exact ⟨fun e => (h ((op X hx).1 x e)).elim,fun e => (h ((op V hv).1 x e)).elim⟩
  obtainₛ J,ran := ⟪ranₛ(F)⟫
  have map : M.IsSetFunctionFromTo pairs F B J := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro Y hy
    obtain_dep ⟨X,_,yx⟩ := fn.2.2 Y hy
    exact ⟨X,(ran X).mpr ⟨Y,yx⟩,yx⟩
  refine ⟨J,ZF.finite_image_l pairs zf hw fb map ?_,?_,?_⟩
  · intro X hx
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    exact ⟨Y,fn.input_mem_of_pairMember yx,yx⟩
  · intro X hx
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    exact fn.output_mem_of_pairMember yx
  intro x hx
  obtain_dep ⟨f,hf,fx⟩ := code Z alphabet ne sp ((power x).mp hx)
  obtain_dep ⟨Y,hy,fy⟩ := subcover f hf
  obtain_dep ⟨X,jx,yx⟩ := map.2.2 Y hy
  exact ⟨X,jx,(pull_mem Z ((edge Y X).mp yx).2.2 hf fx).mp fy⟩

theorem full (hw : M.IsOmega w) (P : M.Domain) : Clopen_d M w P P := by
  obtain ⟨o,_,ho⟩ := hw.1.1
  exact ⟨fun _ h => h,o,ho,fun _ _ _ h _ => h⟩

theoremₛ compact_piece (hw : M.IsOmega w) (power : pow P w)
    (cl : Clopen_d M w P A) (op : ∀ X, M.mem X I → Open_d M w P X)
    (cover : ∀ x, M.mem x A → ∃ X, M.mem X I ∧ M.mem x X) :
    ∃ J, fin J ∧ M.MemberSubset J I ∧ ∀ x, M.mem x A → ∃ X, M.mem X J ∧ M.mem x X := by
  obtainₛ V,cut := ⟪x ∈ P | x ∉ A⟫
  obtainₛ L,pair := ⟪{V,V}⟫
  obtainₛ K,un := ⟪I ∪ L⟫
  obtain_dep ⟨B,fb,bk,hit⟩ := compact Z hw power (I := K) (by
    intro X hx
    rcases (un X).mp hx with h | h
    · exact op X h
    have e := ((pair X).mp h).elim id id
    subst X
    exact open_of_clopen (clopen_diff Z hw (full hw P) cl cut)) (by
    intro x hx
    by_cases h : M.mem x A
    · obtain_dep ⟨X,hX,xX⟩ := cover x h
      exact ⟨X,(un X).mpr (.inl hX),xX⟩
    exact ⟨V,(un V).mpr (.inr ((pair V).mpr (.inl rfl))),(cut x).mpr ⟨hx,h⟩⟩)
  obtainₛ J,jb := ⟪X ∈ B | X ∈ I⟫
  refine ⟨J,ZF.finite_subset_l pairs zf fb (fun X h => ((jb X).mp h).1),
    fun X h => ((jb X).mp h).2,?_⟩
  intro x hx
  obtain_dep ⟨X,hX,xX⟩ := hit x (cl.1 x hx)
  refine ⟨X,(jb X).mpr ⟨hX,?_⟩,xX⟩
  rcases (un X).mp (bk X hX) with h | h
  · exact h
  have e := ((pair X).mp h).elim id id
  subst X
  exact (((cut x).mp xX).2 hx).elim

end CantorMass
end InfinitaryCombinatorics.CountableSupport
