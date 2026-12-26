import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ActiveLists
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLowFunction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGeneration

/-! # The last level with the old power set is regular at the cut

We only need single-valuedness on actual ordered pairs. Before applying
the upstream partial-function estimate, discard any non-pairs.
在首次增加子集之前，部分图在旧域上的旧序数值有界。先剔除非有序对元素。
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

include Z in
theoremₛ power_regular (hw : M.IsOmega w) (lc : M.IsLimitOrdinal χ)
    (lim : M.IsLimitOrdinal β) (lv : Ja_value_d A β V) (ht : Ra_height_d β V)
    (cb : M.mem χ β) (num : Ra_local_size_d χ β V)
    (cut : Ra_power_cut_d A β V χ a X) : RegularCut (M := M) X β := by
  refine ⟨lim,?_⟩
  intro d db q qx un
  rcases KP.ordinal_trichotomy_l k lim.1 cut.ordinal with eq | ba | ab
  · subst a
    obtain rfl := ja_value_unique_l K₀ lv cut.level
    haveₛ⟨r,rb,bound⟩ := ja_graph_bound_l Z lim.1 lv ht qx
    exact ⟨r,rb,fun x _ y yb xy => bound x y xy (lim.1.mem yb)⟩
  · have dv := ((ht d).mp db).1
    have bx := ja_value_ordinals_l K₀ cut.ordinal cut.level _ ba
    have dx := ja_value_trans_l K₀ cut.level _ bx _ db
    have cl := (ja_value_closed_l K₀ cut.ordinal cut.level).1
    haveₛ⟨P,px,prod⟩ := cl.exists_l k .prod dx bx dx
    haveₛ⟨E,ex,diff⟩ := cl.exists_l k .diff qx px qx
    haveₛ⟨f,fx,read⟩ := cl.exists_l k .diff qx ex qx
    have sub : M.MemberSubset f q := fun _ h => ((read _).mp h).1
    have rel : M.IsSetRelation I f := by
      intro z zf
      have zp : M.mem z P := Classical.byContradiction fun h =>
        ((read z).mp zf).2 ((diff z).mpr ⟨sub z zf,h⟩)
      haveₛ⟨x,y,_,_,tag⟩ := (prod z).mp zp
      exact ⟨x,y,tag⟩
    have old x y (xy : Rd_entry_d x y f) : Rd_entry_d x y q :=
      xy.imp fun z h => ⟨h.1,sub z h.2⟩
    have fn : M.IsSetFunction I f :=
      ⟨rel,fun x y z xy xz => Z.1.eq_of_same_members y z (un x y z (old x y xy) (old x z xz))⟩
    haveₛ⟨r,rb,bound⟩ := cut.output_bound_l Z hw lc lim lv ht cb num dv fx fn
    refine ⟨r,rb,?_⟩
    rintro x xd y yb ⟨z,tag,zq⟩
    exact bound x xd y yb ⟨z,tag,(read z).mpr ⟨zq,fun h =>
      ((diff z).mp h).2 ((prod z).mpr ⟨x,y,xd,yb,tag⟩)⟩⟩
  exact (KP.mem_irrefl_d k a (cut.above _ ab)).elim

end InfinitaryCombinatorics.DoddJensen.Guessing
