import InfinitaryCombinatorics.InnerModel.Lists.InteriorChain
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedEnumeration

/-! # Generated levels with an interior regular cut

Adapted from the packet argument of YesMetaZFC, PredicateGeneratedEnumeration
(Apache-2.0). The small injections may now live above the level at the
cut. Their composites are formed in the ambient generated level.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {χ β w A α X V ρ p : M.Domain}

theoremₛ interior_chain (hw : M.IsOmega w) (lb : M.IsLimitOrdinal β)
    (lv : Ja_value_d A β V) (ht : Ra_height_d β V)
    (cb : M.mem χ β) (num : Ra_local_size_d χ β X)
    (o : M.IsOrdinal α) (level : Ja_value_d A α X)
    (bx : M.mem β X) (rb : M.mem ρ β) (gen : Ra_generated_d k w A X ρ p) :
    ∃ L, Ra_chain_d k χ β X L := by
  have sub : M.MemberSubset β α := by
    rcases KP.ordinal_trichotomy_l k lb.1 o with eq | lt | gt
    · exact fun z hz => eq ▸ hz
    · exact o.transitive _ lt
    · have xv := ja_value_mono_l K₀ (lb.1.transitive _ gt) level lv
      exact (KP.mem_irrefl_d k β ((ht β).mpr ⟨xv β bx,lb.1⟩)).elim
  have vx := ja_value_mono_l K₀ sub lv level
  have tx := ja_value_trans_l K₀ level
  have rv := ((ht ρ).mp rb).1
  haveₛ⟨B,γ,J,T,cap,og,ord,seed,hull⟩ := gen
  have px := hull.1 p ((seed p).mpr (.inr rfl))
  have lx := ja_value_trace_l K₀ o level cap
  have cl := ja_value_closed_l K₀ o lx
  haveₛ⟨c,R,hs⟩ := spred_exists_l I Z ⟨p,px⟩ (fun y h => (cap.1 y h).1)
  haveₛ⟨a,ab,D,ld,rd⟩ := (ja_limit_l K₀ lb lv ρ).mp rv
  have dv := ja_value_mem_l K₀ ab ld lv
  have dx : M.MemberSubset D X := fun _ h => vx _ (ja_value_trans_l K₀ lv _ dv _ h)
  have name y (yx : M.mem y X) := hull.names_l Z hw o lx hs (fun _ _ => Iff.rfl)
    og ord seed (ja_value_closed_l K₀ (lb.1.mem ab) ld).1 (ja_value_trans_l K₀ ld ρ rd)
    (ja_nat_subset_l Z hw ld rd) dx yx
  haveₛ⟨U,j,h,uv,tr,du,jb,hv,subinj⟩ := ja_earlier_number_l Z hw lb lv ht dv
  haveₛ⟨g,gx,lg⟩ := num j jb
  haveₛ⟨f,fx,inj⟩ := ja_comp_inj_l Z o level (vx _ uv) (vx _ ((ht j).mp jb).1)
    (vx _ ((ht χ).mp cb).1) (vx _ hv) gx subinj ((co_inj0_iff_l k).mp lg)
  haveₛ⟨H,ch,read⟩ := rnm_packets_l Z hs hw o lx cl px fx
  haveₛ⟨P,G,_,cp,proj,fn,actual,has⟩ := ch.choose_witness_l Z o lx
  have cover y (yx : M.mem y X) : ∃ i, M.mem i χ ∧ Rd_entry_d i y G := by
    haveₛ⟨w,wd,nm⟩ := name y yx
    haveₛ⟨i,id',wi⟩ := inj.1.2.2 w (tr D du w wd)
    have ix := vx _ ((ht i).mp (lb.1.transitive _ cb _ id')).1
    haveₛ⟨s,sx,sh,pack⟩ := (read i y ix yx).mpr ⟨w,dx _ wd,wi,nm.1⟩
    haveₛ⟨z,iz⟩ := has via []
    haveₛ⟨t,tt,th,choose⟩ := actual i z iz
    have zx := (choose.local_l tx tt).2.1
    haveₛ⟨u,_,ui,val⟩ := (read i z ix zx).mp ⟨t,tt,th,choose⟩
    obtain rfl := inj.2 w u i wi ui
    exact ⟨i,id',nm.2 z zx val ▸ iz⟩
  have un : Ra_unbounded_d χ β G := by
    intro x xb
    haveₛ⟨y,yb,xy⟩ := lb.2.2 x xb
    haveₛ⟨i,id',iy⟩ := cover y (vx _ ((ht y).mp yb).1)
    exact ⟨i,id',y,yb,iy,xy⟩
  haveₛ⟨L,chain,_⟩ := ja_witness_chain_l Z o lx cp proj fn un
  exact ⟨L,chain⟩

theoremₛ RegularCut.generated (cut : RegularCut (M := M) X β)
    (hw : M.IsOmega w) (lc : M.IsLimitOrdinal χ) (cb : M.mem χ β)
    (lv : Ja_value_d A β V) (ht : Ra_height_d β V)
    (num : Ra_local_size_d χ β X)
    (o : M.IsOrdinal α) (level : Ja_value_d A α X)
    (bx : M.mem β X) (rb : M.mem ρ β) (gen : Ra_generated_d k w A X ρ p) :
    ShortCuts I χ β X := by
  haveₛ⟨L,chain⟩ := interior_chain Z hw cut.1 lv ht cb num o level bx rb gen
  haveₛ⟨Q,ap⟩ := cut.chain Z o level (ja_value_trans_l K₀ level _ bx) lc cb chain
  exact short_of_approach Z ap

end InfinitaryCombinatorics.DoddJensen.Guessing
