import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Codes

/-! # Trace codes are closed under inverse images of local shifts

A fixed club suffices. The smaller model need not contain a code for
that club or share the larger model's internal notion of a club.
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

theoremₛ TraceCode.pull (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (tr : M.TransitiveSet P) (cp : Rd_closed_d P)
    (sm : M.MemberSubset s μ) (lm : M.MemberSubset l μ) (xm : M.MemberSubset ξ μ)
    (ol : M.IsOrdinal l) (mm : Rd_entry_d μ μ g) (fixed : ∀ x, M.mem x s → Rd_entry_d x x g)
    (index : ∀ x, M.mem x l → Rd_entry_d x x g) (low : ∀ x, M.mem x ξ → Rd_entry_d x x g)
    (cd : Oc_club_d μ D) (fix : ∀ x, M.mem x D → Rd_entry_d x x g)
    (ab : Rd_entry_d x y g) (code : TraceCode (M := M) s μ ξ l B y) :
    TraceCode (M := M) s μ ξ l B x := by
  haveₛ⟨Y,R,T,q,tag,cy,my,qy,fr,ft,trace⟩ := code
  haveₛ⟨X,G,F,p,tag',xy,gr,ut,pq⟩ := pull_packed Z m cp ab tag
  have cx := pull_closed Z m tr cp xy cy
  have mx : M.MemberSubset μ X := by
    transferₛ from my via m.delta using [mm,xy] reading Formula.satisfies_subset_iff
  have px := (mem_transfer Z m pq xy).mpr qy
  have fg := (graph_transfer Z m xy gr).mpr fr
  have ff := (graph_transfer Z m xy ut).mpr ft
  refine ⟨X,G,F,p,tag',cx,mx,px,fg,ff,?_⟩
  obtainₛ j,r := ⟪g ↾ X⟫ using I
  have a : WindowData k X G F s μ p l :=
    ⟨cx,fn0_function_l k fg,fn0_function_l k ff,fun z h => mx _ (sm _ h),mx,px,fun z h => mx _ (lm _ h)⟩
  have b : WindowData k Y R T s μ q l :=
    ⟨cy,fn0_function_l k fr,fn0_function_l k ft,fun z h => my _ (sm _ h),my,qy,fun z h => my _ (lm _ h)⟩
  have past z (zm : M.mem z μ) (zz : Rd_entry_d z z g) : Rd_entry_d z z j :=
    (r.2 z z).mpr ⟨mx _ zm,zz⟩
  have comm := section_comm Z m tr xy ut r a.high b.high
  have move : WindowMap k X G F s p Y R T q l j :=
    ⟨section_map Z m tr xy r,section_comm Z m tr xy gr r a.low b.low,
      fun _ _ u v h t uv _ => comm u v h t uv,
      fun z zs => past _ (sm _ zs) (fixed _ zs),fun z zl => past _ (lm _ zl) (index _ zl),
      (r.2 p q).mpr ⟨px,pq⟩⟩
  exact (move.clubTrace Z hw wm reg a b ol cd (fun z zd => past _ (cd.1.1 _ zd) (fix _ zd))
    (fun z zx => past _ (xm _ zx) (low _ zx))).mpr trace

end InfinitaryCombinatorics.DoddJensen.Guessing
