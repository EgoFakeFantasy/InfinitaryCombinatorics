import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Return
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Codes

/-! # Moving the last seed in an actual one-measure iterate

One threshold for the packed window fixes the level, both operations
and the parameter. A gap shift past the threshold moves one critical
point, fixes every earlier critical point, and fixes a club at μ.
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

variable {U₀ X₀ P g : M.Domain}

theoremₛ fixed_window (data : WindowData k X G F s μ p l)
    (m : Ra_delta_map_d k T T g) (tr : M.TransitiveSet T) (ct : Rd_closed_d T)
    (tag : PackedWindow (M := M) z X G F p) (zz : Rd_entry_d z z g)
    (ss : ∀ x, M.mem x s → Rd_entry_d x x g) (ll : ∀ x, M.mem x l → Rd_entry_d x x g) :
    ∃ j, WindowMap k X G F s p X G F p l j ∧
      ∀ x, M.mem x μ → ∀ y, Rd_entry_d x y g → Rd_entry_d x y j := by
  haveₛ⟨_,_,_,_,⟨_,_,ax,bx,u⟩,xx,gg,ff,pp⟩ := pull_packed Z m ct zz tag
  haveₛ⟨_,_,ay,by',v⟩ := tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M u v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ay ax
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M by' bx
  obtainₛ j,r := ⟪g ↾ X⟫ using I
  have comm := section_comm Z m tr xx ff r data.high data.high
  exact ⟨j,⟨section_map Z m tr xx r,section_comm Z m tr xx gg r data.low data.low,
    fun _ _ u v h t uv _ => comm u v h t uv,
    fun z zs => (r.2 _ _).mpr ⟨data.small _ zs,ss _ zs⟩,
    fun z zl => (r.2 _ _).mpr ⟨data.inputs _ zl,ll _ zl⟩,
    (r.2 _ _).mpr ⟨data.param,pp⟩⟩,
    fun _ h _ e => (r.2 _ _).mpr ⟨data.seeds _ h,e⟩⟩

variable (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (run : Dj_high_run_m k d X₀ U₀ μ T V)
include hw wm reg run

theoremₛ later_seed (am : M.mem a μ) (ce : Oc_club_d μ E) :
    ∃ b y, M.mem a b ∧ M.mem b μ ∧ M.mem y E ∧ Rd_entry_d b y run.N := by
  haveₛ⟨c,cm,ac⟩ := reg.isLimitOrdinal.2.2 a am
  haveₛ⟨D,cd,tail⟩ := run.tail_club_l Z cm
  haveₛ⟨L,cl,both⟩ := oc_inter_club_l I Z hw wm reg ce cd
  haveₛ⟨y,yl,_⟩ := cl.2 a am
  haveₛ⟨ye,yd⟩ := (both y).mp yl
  haveₛ⟨b,bc,by'⟩ := (tail y).mp yd
  have bm := (run.column.bound_l by').1
  have ab := (reg.isCardinal.1.compare_eq_l Z.1 cm bm).elim (fun eq => eq ▸ ac)
    (fun t => (reg.isCardinal.1.mem bm).transitive _ (t.resolve_right bc) _ ac)
  exact ⟨b,y,ab,bm,ye,by'⟩

theoremₛ tail_moves (ux : M.MemberSubset U₀ X₀)
    (data : WindowData k X G F s μ p l) (xt : M.mem X T) (gt : M.mem G T)
    (ft : M.mem F T) (pt : M.mem p T) (sd : M.MemberSubset s d)
    (ld : M.MemberSubset l d) (bd : M.MemberSubset β d) (bm : M.MemberSubset β μ) :
    ∃ δ, M.mem δ μ ∧ MovingSeeds k X G F s p l run.N δ μ β := by
  have st := run.stage_l Z
  have ct := (st.level.closed_l K₀).1
  haveₛ⟨z,zt,tag⟩ := pack_window Z ct xt gt ft pt
  have leg := (run.leg_l Z).base_l Z ux
  obtainₛ P,ran := ⟪ranₛ(run.f)⟫ via (leg.1.inject_l Z).1
  haveₛ⟨c,cm,fixed⟩ := run.threshold_l Z hw ux ran zt
  haveₛ⟨δ,dm,cd⟩ := reg.isLimitOrdinal.2.2 c cm
  refine ⟨δ,dm,?_⟩
  intro a am ad E ce
  have ca := (reg.isCardinal.1.compare_eq_l Z.1 dm am).elim (fun eq => eq ▸ cd)
    (fun t => (reg.isCardinal.1.mem am).transitive _ (t.resolve_right ad) _ cd)
  haveₛ⟨b,y,ab,bm',ye,by'⟩ := later_seed C hw wm reg run am ce
  obtainₛ α,step := ⟪succₛ(μ)⟫
  haveₛ⟨f,_,_,gap,_⟩ := ot_gap_reindex_l I Z reg ab bm' step
  haveₛ⟨g,act⟩ := run.history.seed_shift_l Z run.empty run.root run.tip run.leg ux
    run.length reg run.res ran gap
  have base := act.base_l Z st leg.2.1
  have m : Ra_delta_map_d k T T g := ⟨base.inject_l Z,fun {_ _} => base.delta_l Z⟩
  have low x (xd : M.mem x d) := act.2.2.1 x ((ran x).mpr ⟨x,leg.2.2.2 x xd⟩)
  haveₛ⟨j,map,maps⟩ := fixed_window C data m base.trans ct tag (fixed ca gap act)
    (fun _ h => low _ (sd _ h)) (fun _ h => low _ (ld _ h))
  haveₛ⟨B,cb,fix⟩ := run.fixed_tail_l C hw wm reg gap act
  refine ⟨j,B,map,fun x xb => maps _ (bm _ xb) _ (low _ (bd _ xb)),cb,
    fun x xB => maps _ (cb.1.1 _ xB) _ (fix x xB),?_,?_⟩
  · intro i ia x ix
    exact maps _ (run.column.bound_l ix).2 _ (act.2.2.2 i i x x (gap.fix_l I ia) ix ix)
  · intro x ax
    exact ⟨y,ye,maps _ (run.column.bound_l ax).2 _ (act.2.2.2 a b x y (gap.move_l I) ax by')⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
