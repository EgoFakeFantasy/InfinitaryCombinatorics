import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClubMap
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinGraph

/-! # Weak operations commute with finite maps

Only the numbering coordinate needs preservation of the cut. The rest uses
bounded elementarity of the map.
比较映射只须在编号坐标上保持截点，另三个坐标由有界初等性控制。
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

variable (src : Ra_ordered_d A X L) (dst : Ra_ordered_d B Y P)
  (emb : Ra_fin_map_d k X A Y B j)

open scoped YesMetaZFC.Tactic.Slim

include Z in
theoremₛ Packed.comm {D E D' E' : M.Domain → M.Domain → Prop}
    (map : Ra_delta_map_d k X Y j)
    (left : Packed (M := M) X G D E) (right : Packed (M := M) Y F D' E')
    (dmap : ∀ ⦃x y a b c⦄, Rd_entry_d x y j → Rd_entry_d a b j → D x a → D' y c → b = c)
    (emap : ∀ ⦃x y a b c⦄, Rd_entry_d x y j → Rd_entry_d a b j → E x a → E' y c → b = c) :
    Ra_comm_d j G F := by
  intro x y u v xy xu yv
  haveₛ⟨a,ax,b,bx,da,eb,tag⟩ := left.2 _ _ xu
  haveₛ⟨c,_,d,_,dc,ed,tag'⟩ := right.2 _ _ yv
  haveₛ⟨w,_,aw⟩ := map.inject.1.2.2 a ax
  haveₛ⟨t,_,bt⟩ := map.inject.1.2.2 b bx
  obtain rfl := dmap xy aw da dc
  obtain rfl := emap xy bt eb ed
  haveₛ⟨z,_,uz⟩ := map.inject.1.2.2 u (left.1.bound_l xu).2
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (p a b) ⟪⌜kpair0_m⌝ₚ(p,a,b)⟫
    delta0 := deltaₛ kpair0_delta_l .. }
  let e (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => X⟩
  have read p a b : φ.denote (e a b) p ↔ KPair_d M p a b := readₛ kpair0_sat_l Z.1 ..
  have move := map.delta φ.delta0 φ.code.closed ((e a b).push u) ((e w t).push z)
    (by rowₛ [uz,aw,bt])
  have h := (read z w t).mp (move.mp ((read u a b).mpr tag))
  exact kpair_unique_l M Z.1 h tag' ▸ uz

include Z src dst emb in
theoremₛ ThinGraph.comm (left : ThinGraph (M := M) χ ξ A X L G)
    (right : ThinGraph (M := M) χ β B Y P F)
    (cc : Rd_entry_d χ χ j)
    (cut : ∀ ⦃x y⦄, Rd_entry_d x y j → (M.mem x ξ ↔ M.mem y β)) :
    Ra_comm_d j G F := by
  haveₛ⟨U,V,one,two,zip⟩ := left
  haveₛ⟨R,T,one',two',zip'⟩ := right
  have map := emb.delta_l Z src.level (dst.trans_l Z) ⟨χ,emb.inject.1.input_mem_of_pairMember cc⟩
  have a := one.comm Z map one'
    (fun _ _ _ _ _ xy ab d e => ra_cut_unique_l Z.1 (emb.cut xy ab d) e)
    (fun _ _ _ _ _ xy ab d e => least_member_unique Z dst (emb.pick_l Z src dst xy ab d) e)
  have b := two.comm Z map two'
    (fun _ _ _ _ _ xy ab d e => least_box_unique Z dst (emb.box_l Z src dst xy ab d) e)
    (fun _ _ _ _ _ xy ab d e => thin_number_unique Z dst
      (thin_number_map Z src dst emb cc xy ab (cut xy) d) e)
  exact Packed.comm Z map (D := fun x y => Rd_entry_d x y U) (E := fun x y => Rd_entry_d x y V)
    (D' := fun x y => Rd_entry_d x y R) (E' := fun x y => Rd_entry_d x y T)
    zip zip'
    (fun _ _ _ _ _ xy ab xu yr => emb.inject.1.1.2 _ _ _ ab (a _ _ _ _ xy xu yr))
    (fun _ _ _ _ _ xy ab xv yt => emb.inject.1.1.2 _ _ _ ab (b _ _ _ _ xy xv yt))

end InfinitaryCombinatorics.DoddJensen.Guessing
