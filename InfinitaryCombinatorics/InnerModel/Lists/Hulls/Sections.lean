import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Unavoidable

/-! # Restricting a shift to the level carried by a code

The level, both graphs and the parameter are actual elements of the
ambient model. Only bounded formulas are used to read their images.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P Q f g : M.Domain}
variable (m : Ra_delta_map_d k P Q g)
include m

theoremₛ mem_transfer (xy : Rd_entry_d x y g) (uv : Rd_entry_d U V g) :
    M.mem x U ↔ M.mem y V := by
  transferₛ via m.delta using [xy,uv] reading Formula.satisfies_mem_iff

theoremₛ section_map (tr : M.TransitiveSet P) (xy : Rd_entry_d X Y g)
    (r : M.IsRestrictionOf I j g X) : Ra_delta_map_d k X Y j := by
  have sub : M.MemberSubset X P := tr X (m.inject.1.input_mem_of_pairMember xy)
  have fn := fn0_of_function_l k (r.isSetFunctionFromTo m.inject.1 sub)
  have bound x y (h : Rd_entry_d x y j) : M.mem y Y := by
    haveₛ⟨xx,eg⟩ := (r.2 x y).mp h
    exact (mem_transfer Z m eg xy).mp xx
  refine ⟨⟨fn0_function_l k (fn.retarget_l bound),?_⟩,?_⟩
  · exact fun x z y h t => m.inject.2 x z y ((r.2 _ _).mp h).2 ((r.2 _ _).mp t).2
  · exact fun dp cl ρ σ h => m.delta dp cl ρ σ fun i => ((r.2 _ _).mp (h i)).2

theoremₛ pull_closed (tr : M.TransitiveSet P) (cp : Rd_closed_d P)
    (xy : Rd_entry_d X Y g) (cy : Rd_closed_d Y) : Rd_closed_d X := by
  have sub : M.MemberSubset X P := tr X (m.inject.1.input_mem_of_pairMember xy)
  have push a (ax : M.mem a X) : ∃ b, M.mem b Y ∧ Rd_entry_d a b g := by
    haveₛ⟨b,_,ab⟩ := m.inject.1.2.2 a (sub _ ax)
    exact ⟨b,(mem_transfer Z m ab xy).mp ax,ab⟩
  intro o a b c ax bx cx z tag
  haveₛ⟨u,uy,au⟩ := push a ax
  haveₛ⟨v,vy,bv⟩ := push b bx
  haveₛ⟨t,ty,ct⟩ := push c cx
  haveₛ⟨w,_,zw⟩ := m.inject.1.2.2 z (cp o a b c (sub _ ax) (sub _ bx) (sub _ cx) z tag)
  exact (mem_transfer Z m zw xy).mpr (cy o u v t uy vy ty w ((rud_transfer Z m o au bv ct zw).mp tag))

theoremₛ graph_transfer (xy : Rd_entry_d X Y g) (gt : Rd_entry_d G T g) :
    Fn0_d X X G ↔ Fn0_d Y Y T := by
  transferₛ via m.delta using [xy,gt,fn0_delta_l] reading fn0_sat_l

theoremₛ section_comm (tr : M.TransitiveSet P) (xy : Rd_entry_d X Y g)
    (gt : Rd_entry_d G T g) (r : M.IsRestrictionOf I j g X)
    (fg : M.IsSetFunctionFromTo I G X X) (ft : M.IsSetFunctionFromTo I T Y Y) :
    Ra_comm_d j G T := by
  intro a b c d ab ac bd
  have cx := fg.output_mem_of_pairMember ac
  have ab' := ((r.2 a b).mp ab).2
  haveₛ⟨e,_,ce⟩ := m.inject.1.2.2 c (tr X (m.inject.1.input_mem_of_pairMember xy) c cx)
  have be : Rd_entry_d b e T := by
    transferₛ from ac via m.delta using [ab',ce,gt,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact (r.2 _ _).mpr ⟨cx,ft.1.2 b e d be bd ▸ ce⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
