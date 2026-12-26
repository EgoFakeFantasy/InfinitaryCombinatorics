import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerRegister

/-! # Collapse at a positive first grade

The upstream test collapse supplies the predicate and the embedding.
The two adjacent operations commute on the needed domain by the same
comparison used for the one-measure case.
正等级用测试坍塌定理，窗口比较复用单测度分支的相邻级证明。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

omit site in
theoremₛ PowerCopy.transitive (col : PowerCopy k X A β U N b j ξ)
    (r : M.Domain) (tr : M.TransitiveSet r) (ru : M.MemberSubset r U) :
    ∀ x, M.mem x r → Rd_entry_d x x j := by
  have fn := fn0_of_function_l k col.onto.1.1
  haveₛ⟨f,g,rev⟩ := fn0_inverse_l k fn col.onto.1.2
    (fun y yu => (col.onto.2 y yu).imp fun _ a => a.2)
  have map : Mc_map_d U N f := by
    refine ⟨g,?_,fun _ _ _ _ a b => (col.member ((rev _ _).mp a) ((rev _ _).mp b)).symm⟩
    intro x xn
    haveₛ⟨y,_,xy⟩ := fn.2.1 x xn
    exact ⟨y,(rev _ _).mpr xy⟩
  intro x xr
  haveₛ⟨y,_,yx⟩ := col.onto.2 _ (ru x xr)
  have eq := mc_fixed_transitive_l K₀ tr ru xr
    (map.canonical_l K₀ (ja_value_trans_l K₀ col.level) ((rev _ _).mpr yx))
  exact eq.symm ▸ yx

theoremₛ PowerSite.adjacent (dst : AdjacentGrades k w A χ X A L n m G H F)
    (win : WindowHull (M := M) X G F s χ p l U)
    (iu : M.MemberSubset i U) (au : M.mem A U) (anchor : M.mem β X → M.mem β U)
    (ox : M.IsOrdinal ξ) (cx : M.mem χ ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U)
    (ol : M.IsOrdinal l) (lc : M.mem l χ)
    (row : Accepts I χ χ A s ξ O)
    (data : WindowData k X G F s χ p l)
    (trace : WindowTrace (M := M) X G F s χ p ξ l Y) : M.mem Y O := by
  haveₛ⟨a,oa,lx⟩ := site.level
  haveₛ⟨g,og,ord⟩ := dst.order.order
  haveₛ⟨c,R,hs⟩ := spred_exists_l I Z ⟨χ,dst.top⟩ (site.trans C _ (site.ax C))
  have xu : M.MemberSubset ξ U := fun x h => ((seg _).mp h).2
  have wu : M.MemberSubset w U := fun _ h => xu _
    (ox.transitive χ cx _ (site.limit.1.transitive _ site.wc _ h))
  have ix : M.MemberSubset i ξ := fun x h =>
    (seg _).mpr ⟨site.regular.1.1.transitive i site.ib x h,iu x h⟩
  haveₛ⟨b,N,j,ob,ln,_,emb,bij,fix,aa⟩ := win.closed.collapse_l Z site.omega oa lx og ord hs
    dst.low wu ox.transitive xu ix site.rel au
  have tn := ja_value_trans_l K₀ ln
  have map := emb.bounded_l k tn (site.trans C)
  have cp : PowerCopy k X A β U N b j ξ := by
    refine ⟨ob,ln,map,bij,?_,fix,seg,anchor⟩
    haveₛ⟨_,_,_,_,sn,sx,h⟩ := emb
    exact fun _ _ _ _ x y => (h.s0_l I).mem_l k sn sx x y
  have an := map.inject.1.input_mem_of_pairMember aa
  have cut : Ra_cut_d A N A := ⟨fun _ h => ⟨tn _ an _ h,h⟩,fun _ _ h => h⟩
  have cn := map.inject.1.input_mem_of_pairMember (fix χ cx)
  haveₛ⟨_,high⟩ := dst.high
  haveₛ⟨L',G',H',F',src⟩ := adjacent_grades Z site.omega cn ⟨b,ob,ln⟩ cut dst.succ high.unfold_l.1
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ A N
  haveₛ⟨gw,_,fw⟩ := src.store Z site.omega step
  haveₛ⟨V,hi,lo⟩ := win
  haveₛ⟨q,qn,qp⟩ := bij.2 _ (lo.2.2.1 _ hi.2.1)
  have comp := dst.windowMap_of_embedding Z site.omega ⟨V,hi,lo⟩ emb bij (cp.transitive C)
    site.ordinal.transitive ol.transitive src qp
  haveₛ⟨_,h'⟩ := src.high
  exact cp.register C site ox cx ol lc row data trace step gw fw
    src.low.functions_l.1 h'.functions_l.1 qn comp

end InfinitaryCombinatorics.DoddJensen.Guessing
