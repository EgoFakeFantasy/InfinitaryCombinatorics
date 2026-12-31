import LaverSlowFusion
import PureCover
import PureWindows

/-! The Laver property for arbitrary internally bounded name tables. -/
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

/-- Stage j has exactly j+1 slots, starting at one. -/
theoremₛ costs (hw : M.IsOmega ω) :
    ∃ G, Narrow.Costs pairs ω G ∧ ∀ i k, Entry_d M i k G → M.SuccessorOf k i := by
  obtain_dep ⟨G,bud,step⟩ := Narrow.successor_width Z hw
  have fn := bud.1.1
  refine ⟨G,⟨?_,fn.1.2,?_,?_⟩,step⟩
  · intro i hi
    obtain_dep ⟨k,_,ik⟩ := fn.2.2 i hi
    exact ⟨k,ik⟩
  · exact fun i k ik => ⟨k,fn.output_mem_of_pairMember ik,
      ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  intro o k empty ok x y hx hy
  have eq a (ha : M.mem a k) : a = o := Z.1.eq_of_same_members a o
    (((step o k ok a).mp ha).elim (fun h => (empty a h).elim) id)
  exact (eq x hx).trans (eq y hy).symm

/-- The list at the stage paying for coordinate i covers the fusion
and is predense below it. Pure decision on this list supplies at most
one possible letter per slot. -/
theoremₛ table_capture (hw : M.IsOmega ω) (pos : order)
    (test : Narrow.Test_d pairs ω a W) : Narrow.Captures M ω a W A T := by
  intro H tab valid p hp
  obtain_dep ⟨B,R,m⟩ := auxiliary Z hw pos
  obtain_dep ⟨h,width,space⟩ := test.2
  obtain_dep ⟨G,cost,step⟩ := costs Z hw
  obtain_dep ⟨F,fn,windows⟩ := Narrow.windows Z hw width cost
  obtain_dep ⟨J,colors⟩ := Stem.colors Z hw
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨_,tree,z,tr⟩ := trees Z pos hp
  obtain_dep ⟨E,X,L,run,ol,sub⟩ := play Z hw pos m tab valid test.1 fn colors hp tr empty ho
  obtain_dep ⟨q,hq,cover⟩ := slow_fusion Z hw pos m colors run (tree.1 z tr.1)
  have qp : M.MemberSubset q p := by
    intro x hx
    obtain_dep ⟨j,r,jr,xr⟩ := cover o L ol x hx
    exact sub j r jr x xr
  refine ⟨q,hq,(pos.2.2.2 q p).mpr ⟨hq,hp,qp⟩,Narrow.assemble Z hw test.1 width space ?_⟩
  intro i k b ik ib
  obtain_dep ⟨j,d,Y,hj,jd,id',jy,cap⟩ := windows i k ik
  obtain_dep ⟨K,_,jk⟩ := run.fn.2.2 j hj
  obtain_dep ⟨l,c,jl,jc,fk,answers,_⟩ := run.stage j K jk
  have eq := jl.eq Z.1 (step j Y jy)
  have same := fn.1.2 j c d jc jd
  subst l c
  apply Narrow.cover_word Z tab valid test.1 ib id' fk cap answers
  intro r hr rq
  exact finite_cover Z hw pos m (by
    obtain_dep ⟨u,ju,hu⟩ := hw.1.2 j hj
    exact ju.eq Z.1 (step j Y jy) ▸ hu) fk hr
    (fun x hx => cover j K jk x (((pos.2.2.2 r q).mp rq).2.2 x hx))

end Laver
end InfinitaryCombinatorics.CountableSupport
