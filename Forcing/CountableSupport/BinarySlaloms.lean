import BinaryCrossing
import SlalomSentence

/-! Full Laver property for the two perfect-tree factors and all rows of their iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

/-- Read the first short block before starting the run. At later
coordinates use the first responding front. The width may grow arbitrarily
slowly relative to the heights of the splitting nodes. -/
theoremₛ captures (hw : M.IsOmega ω) (pos : ord) (test : Narrow.Test_d pairs ω a W) :
    Narrow.Captures M ω a W A T := by
  intro H table valid p hp
  obtain_dep ⟨h,width,space⟩ := test.2
  obtain_dep ⟨F,fn,law⟩ := thresholds Z hw ((pos.cond p).mp hp).1.1 width
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨d,hd,od⟩ := fn.2.2 o ho
  obtain_dep ⟨r,hr,rp,first⟩ := answers Z hw table hd hp
  obtain_dep ⟨z,J,zr,run,sch⟩ := schedule Z hw pos empty ho hr table fn
  obtain_dep ⟨q,meet,hq,qz⟩ := fusion Z hw pos run
  have qr := (pos.edge q r).mpr ⟨hq,hr,go qz zr⟩
  refine ⟨q,hq,table.trans q r p hq hr hp qr rp,Narrow.assemble Z hw test.1 width space ?_⟩
  intro i k m ik im
  by_cases early : M.mem i d
  · obtain_dep ⟨x,_,mark⟩ := first i early
    obtain_dep ⟨t,ft,law⟩ := ZF.exists_constantFunction zf pairs (source := k) (valid r i x mark m im)
    obtain_dep ⟨j,hj⟩ := width.1.2 i k ik
    refine ⟨t,ft,?_⟩
    intro u hu uq
    exact ⟨u,hu,table.refl u hu,j,x,(law j x).mpr ⟨hj,rfl⟩,
      table.down r u hr hu (table.trans u q r hu hq hr uq qr) i x mark⟩
  obtain_dep ⟨l,v,c,hl,sub,response,ic,cap⟩ := crossing Z hw empty width fn law run sch meet od early ik
  exact front_word Z hw pos table valid test.1 im hl sub response ic cap

theoremₛ narrow_step (L : BinarySchema 1) (top : TreeFactor.Full.{u} L) (pos : Presents.{u} L) :
    Narrow.Step.{u} (TreeFactor.formula L) := by
  apply Narrow.step_of_tables _ (TreeFactor.ordered L top)
  intro N C η sat
  obtain_dep ⟨w,B,b,hw,order⟩ := pos N C η sat
  have pre := ((TreeFactor.ordered L top).valid N C η sat).1
  refine ⟨⟨pre.1,pre.2,?_⟩,?_⟩
  · intro p _ h
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) _
      ((order.edge p _).mp h).2.1).elim
  intro z a W hz test
  have eq := Structure.IsOmega.eq_l C.1 hw hz
  subst z
  exact captures C hw order test

end BinaryTree

theoremₛ Sacks.derives_laver_iteration : Derives ZFC (Narrow.forced Sacks.formula) :=
  Narrow.derives _ Sacks.presentation.projections (BinaryTree.narrow_step _ Sacks.full Sacks.presents)

theoremₛ Silver.derives_laver_iteration : Derives ZFC (Narrow.forced Silver.formula) :=
  Narrow.derives _ Silver.presentation.projections (BinaryTree.narrow_step _ Silver.full Silver.presents)

end InfinitaryCombinatorics.CountableSupport
