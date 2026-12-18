import LaverAmend

/-! One more live trunk, with only one extra possible answer per coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

/-- Add one child above the requested trunk. For an index not yet
present, use the last trunk of the list. -/
theoremₛ visit (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (fn : M.IsSetFunctionFromTo pairs F ω ω)
    (colors : Stem.Colors pairs ω J) (hi : M.mem i ω) (ij : M.SuccessorOf j i)
    (old : Batch_d pairs ω S A T H F z i L) :
    ∃ K, Batch_d pairs ω S A T H F z j K ∧ Visits_d pairs ω J i L K := by
  obtain_dep ⟨k,_,ik,_,fl,_,closed⟩ := old
  have same := ik.eq Z.1 ij
  subst k
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
  have hj : M.mem j ω := sk.eq Z.1 ij ▸ hk
  obtain_dep ⟨l,jl,_⟩ := hw.1.2 j hj
  obtain_dep ⟨d,hd,jd⟩ := fn.2.2 j hj
  obtain_dep ⟨n,nj,chosen⟩ : ∃ n, M.mem n j ∧ ∀ y, Entry_d M i y J → M.mem y j → y = n := by
    obtain_dep ⟨y,_,iy⟩ := colors.1.2.2 i hi
    by_cases small : M.mem y j
    · exact ⟨y,small,fun x ix _ => colors.1.1.2 i x y ix iy⟩
    exact ⟨i,ij.predecessor_mem,fun x ix xj => (small (colors.1.1.2 i x y ix iy ▸ xj)).elim⟩
  obtain_dep ⟨p,hp,np⟩ := fl.2.2 n nj
  obtain_dep ⟨_,tree,t,tr⟩ := trees Z pos hp
  obtain ⟨_,zt,prev⟩ := closed t ⟨n,p,np,tr⟩
  obtain_dep ⟨b,hb,ib,v,hv,ext⟩ := tr.2.2 t tr.1 (fun _ h => h) i hi
  have tv := Fseq_end_d.subset_l pairs ext
  obtain_dep ⟨q,hq,tq,cut⟩ := restrict Z hw pos m hp hv (tr.2.2 v hv tv)
  obtain_dep ⟨s,hs,ts,sq,reply⟩ := read_block Z hw pos m tab valid fa hq tq hd
  have sp : M.MemberSubset s p := fun x hx => ((cut x).mp (sq x hx)).1
  obtain_dep ⟨K,fk,read,js,link,more⟩ :=
    amend Z hw pos m tab valid fa hd jl fl hs reply ⟨n,p,np,sp⟩
  have keep x (live : Live_d pairs ω L x) : Live_d pairs ω K x := by
    obtain ⟨y,slot⟩ := live
    exact ⟨y,link.1 y x slot⟩
  have fresh : Live_d pairs ω K v := ⟨j,s,js,ts⟩
  refine ⟨K,⟨l,d,jl,jd,fk,read,?_⟩,link,?_⟩
  · intro y hy
    rcases more y hy with old | tr'
    · obtain ⟨ys,zy,cut⟩ := closed y old
      exact ⟨ys,zy,fun x xs zx xy => keep x (cut x xs zx xy)⟩
    have eq := unique_trunk Z hw pos m hs tr' ts
    subst y
    refine ⟨tree.1 v hv,go zt tv,?_⟩
    intro x xs zx xv
    by_cases xt : M.MemberSubset x t
    · exact keep x (prev x xs zx xt)
    have vx := child Z hw m xs ext xt (.inl xv)
    exact (Z.1.eq_of_same_members x v (fun u => ⟨xv u,vx u⟩)).symm ▸ fresh
  rintro y x iy ⟨r,yr,tx⟩
  have yn := chosen y iy (fl.input_mem_of_pairMember yr)
  subst y
  have rp := fl.1.2 n r p yr np
  subst r
  have xt := unique_trunk Z hw pos m hp tx tr
  subst x
  exact ⟨b,hb,ib,v,ext,fresh⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
