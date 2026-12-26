import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Window

/-! # Transport of closed sets using only a local link

The embedding commutes with the operation on the target hull. No
commutation outside this hull is assumed, even for the higher grade.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (f : Ra_delta_map_d k X Y j)
include f

theoremₛ rud_transfer {a a' b b' z z' x x' : M.Domain} (r : Rd_sym)
    (aa : Rd_entry_d a a' j) (bb : Rd_entry_d b b' j)
    (zz : Rd_entry_d z z' j) (xx : Rd_entry_d x x' j) :
    Rd_fun_d r a b z x ↔ Rd_fun_d r a' b' z' x' := by
  let ρ (a b z x : M.Domain) : Env M 4 := ⟨fun i => [a,b,z,x].get i, fun _ => x⟩
  let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read a b z x : Formula.satisfies (ρ a b z x) φ ↔ Rd_fun_d r a b z x := rd_graph_sat_l k ..
  have test := f.delta (φ := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (ρ a b z x) (ρ a' b' z' x') (by rowₛ)
  balance [read]

theoremₛ closed_preimage (cx : Rd_closed_d X) (ff : M.IsSetFunctionFromTo I F Y Y)
    (cl : Ra_tclosed_d Y F W) (link : Ra_link_d j W G F)
    (pre : ∀ x, M.mem x V ↔ ∃ y, M.mem y W ∧ Rd_entry_d x y j) :
    Ra_tclosed_d X G V := by
  have sub : M.MemberSubset V X := by
    intro x xv
    haveₛ⟨_,_,xy⟩ := (pre x).mp xv
    exact f.inject.1.input_mem_of_pairMember xy
  refine ⟨sub,?_,?_⟩
  · intro o a b c av bv cv x hx
    haveₛ⟨r,rw,ar⟩ := (pre a).mp av
    haveₛ⟨s,sw,bs⟩ := (pre b).mp bv
    haveₛ⟨t,tw,ct⟩ := (pre c).mp cv
    haveₛ⟨y,_,xy⟩ := f.inject.1.2.2 x (cx o a b c (sub _ av) (sub _ bv) (sub _ cv) x hx)
    exact (pre x).mpr ⟨y,cl.2.1 o r s t rw sw tw y ((rud_transfer Z f o ar bs ct xy).mp hx),xy⟩
  · intro a av x ax
    haveₛ⟨r,rw,ar⟩ := (pre a).mp av
    haveₛ⟨y,_,ry⟩ := ff.2.2 r (cl.1 _ rw)
    exact (pre x).mpr ⟨y,cl.2.2 r rw y ry,link a r x y ar rw ax ry⟩

theoremₛ closed_image (fn : M.IsSetFunctionFromTo I G X X)
    (cl : Ra_tclosed_d X G V) (link : Ra_link_d j U G F)
    (sub : M.MemberSubset W U) (image : ∀ y, M.mem y W ↔ ∃ x, M.mem x V ∧ Rd_entry_d x y j) :
    Ra_tclosed_d Y F W := by
  have push x y (xv : M.mem x V) (xy : Rd_entry_d x y j) := (image y).mpr ⟨x,xv,xy⟩
  refine ⟨fun y h => ?_,?_,?_⟩
  · haveₛ⟨_,_,xy⟩ := (image y).mp h
    exact f.inject.1.output_mem_of_pairMember xy
  · intro o a b c h₁ h₂ h₃ y val
    haveₛ⟨r,rv,ra⟩ := (image a).mp h₁
    haveₛ⟨s,sv,sb⟩ := (image b).mp h₂
    haveₛ⟨t,tv,tc⟩ := (image c).mp h₃
    haveₛ⟨x,xv,hx⟩ := cl.2.1.exists_l k o rv sv tv
    haveₛ⟨z,_,xz⟩ := f.inject.1.2.2 x (cl.1 _ xv)
    have hz := (rud_transfer Z f o ra sb tc xz).mp hx
    exact rd_fun_unique_l Z.1 hz val ▸ push x z xv xz
  · intro a aw y ay
    haveₛ⟨r,rv,ra⟩ := (image a).mp aw
    haveₛ⟨x,_,rx⟩ := fn.2.2 r (cl.1 _ rv)
    exact push x y (cl.2.2 _ rv _ rx) (link _ _ _ _ ra (sub _ aw) rx ay)

end InfinitaryCombinatorics.DoddJensen.Guessing
