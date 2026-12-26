import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinPair
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemLocalMap

/-! # Moving a window across a weak embedding

The lower graph commutes everywhere. For the first Skolem flag we need only
reflection on the upper hull, which lies in the image.
弱图全域交换，第零级标志只在像中的上壳上比较。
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
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

variable (hw : M.IsOmega w)
  (src : ThinPair k w χ ξ P N B L' G' F')
  (dst : ThinPair k w χ β P X A L G F)
  (emb : Ra_fin_map_d k N B X A j)
include Z hw src dst emb

theoremₛ ThinPair.link (cl : Ra_tclosed_d X F U) (yu : M.mem y U)
    (ran : ∀ z, M.mem z U → ∃ x, Rd_entry_d x z j) :
    Ra_link_d j U F' F := by
  haveₛ⟨x,xy⟩ := ran y yu
  haveₛ⟨a,oa,hx⟩ := src.order.level
  haveₛ⟨b,ob,hy⟩ := dst.order.level
  haveₛ⟨g,og,hl⟩ := src.order.order
  haveₛ⟨d,od,hp⟩ := dst.order.order
  haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨x,emb.inject.1.input_mem_of_pairMember xy⟩
    (show M.MemberSubset B N from fun _ h => (src.cut.1 _ h).1)
  haveₛ⟨e,S,sy⟩ := spred_exists_l I Z ⟨y,cl.1 y yu⟩
    (show M.MemberSubset A X from fun _ h => (dst.cut.1 _ h).1)
  have f := emb.s0_l Z src.order.level (src.order.closed_l Z) (dst.order.trans_l Z) sx sy
  haveₛ⟨_,_,_,grade⟩ := dst.high
  have sk := cl.skolem_l Z hw ob hy od hp sy grade (cl.2.1.naturals_l Z hw yu)
  exact f.flag_on_l Z hw ob hy od hp sx sy sk ran oa hx og hl (src.flag (Z := Z)) (dst.flag (Z := Z))

theoremₛ ThinPair.windowMap (cc : Rd_entry_d χ χ j)
    (cut : ∀ ⦃x y⦄, Rd_entry_d x y j → (M.mem x ξ ↔ M.mem y β))
    (fixed : ∀ x, M.mem x s → Rd_entry_d x x j)
    (index : ∀ x, M.mem x l → Rd_entry_d x x j) (qp : Rd_entry_d q p j)
    (range : ∀ W, Ra_thull_d X F l p p W → ∀ y, M.mem y W → ∃ x, Rd_entry_d x y j) :
    WindowMap k N G' F' s q X G F p l j := by
  have d := emb.delta_l Z src.order.level (dst.order.trans_l Z) ⟨q,emb.inject.1.input_mem_of_pairMember qp⟩
  refine ⟨d,src.weak.comm Z src.order dst.order emb dst.weak cc cut,?_,fixed,index,qp⟩
  intro W t
  exact src.link Z hw dst emb t.2.2.2.1 t.2.1 (range W t)

end InfinitaryCombinatorics.DoddJensen.Guessing
