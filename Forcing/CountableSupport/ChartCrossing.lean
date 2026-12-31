import ChartGeneric
import ChartAnswers
import SplitReaders
import ChartSelection

/-! Carry unbounded marks forward and both colours back through the same two-step generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

include Z in
theoremₛ open_tail (gen : Generic_d M D V D U) (reach : OpenRows_d M ω D V H)
    (hj : M.mem j ω) (hi : M.mem i ω) :
    ∃ n, M.mem n ω ∧ M.mem i n ∧ ∃ d, U d ∧ RowHit_d M H j n d := by
  obtainₛ E,cut := ⟪d ∈ D | reach_sat_l(ω,H,j,i,d)⟫
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨d,gd,he⟩ := gen.meets p gp E (by
    intro r hr
    obtain_dep ⟨s,hs,sr,hit⟩ := reach.1 r hr.1 j hj i hi
    exact ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp D (eq ▸ hs),sr⟩,(cut s).mpr ⟨hs,hit⟩⟩)
  obtain_dep ⟨_,n,hn,above,hit⟩ := (cut d).mp he
  exact ⟨n,hn,above,d,gd,hit⟩

/-- The two directions of recovery serve different purposes. Original
hits make the chart unbounded. Coloured chart hits then give actual
conditions of the original generic. -/
theoremₛ chart_crossing (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    {G} (gen : Generic_d M D V D G) (g : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ x c, Check_d M b x c → Qval_d M B R B U c (e x))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {Q J s Y q : (later).Domain} {H' : (later).Domain → Prop}
    (va : Qval_d M B R B U A Q) (over : Generic_d (later) Q J Q H')
    (recover : ∀ d a s, M.mem d D → M.mem a B → Row_append_d M α t a s d →
      (G d ↔ U a ∧ ∃ v, Qval_d M B R B U s v ∧ H' v))
    (pos : TreeFactor.TreeOrder_d (M := later) Laver.test (e ω) Q J s)
    (gq : H' q) (protect : AllCharts_d (later) (e ω) Q Y (e X) q)
    (ng : ∀ z, z ∈ Y ↔ Ng_mem_d M B R B U N z)
    (charts : HasCharts M ω α B b t D P N) (hb : M.mem b ω)
    (hp : M.mem H P) (hn : M.mem H N) (rich : OpenRows_d M ω D V H) :
    CoversDigits M ω b H X G := by
  have ez := preserves_zfc_l row.order Z g
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨h,nh,name⟩ := charts H hp hn
  obtain_dep ⟨F,vh⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  obtain ⟨chart,law⟩ := chart_value Z row two repr name g e chk full inj va vh
  have live k (hk : k ∈ e ω) : ∃ n, n ∈ e ω ∧ k ∈ n ∧
      ∃ d, H' d ∧ Entry_d (later) n d F := by
    obtain ⟨i,hi,rfl⟩ := (full ω k).mp hk
    obtain_dep ⟨n,h,above,d,gd,hit⟩ := open_tail Z gen rich hb hi
    have hd := (gen.proper d gd).1
    obtain_dep ⟨x,hx,a,u,key,app⟩ := (repr.conditions d).mp hd
    obtain_dep ⟨ga,y,vu,gy⟩ := (recover d a u hd ((two_step_mem_l two key).mp hx).2.1.1 app).mp gd
    exact ⟨e n,mem.mpr h,mem.mpr above,y,gy,(law n h y).mpr ⟨d,a,u,hd,ga,app,vu,hit⟩⟩
  have back n (h : M.mem n ω) y (gy : H' y) (ny : Entry_d (later) (e n) y F) :
      ∃ d, G d ∧ RowHit_d M H b n d := by
    obtain_dep ⟨d,a,u,hd,ga,app,vu,hit⟩ := (law n h y).mp ny
    exact ⟨d,(recover d a u hd (g.proper a ga).1 app).mpr ⟨ga,y,vu,gy⟩,hit⟩
  intro i hi
  obtain_dep ⟨⟨a,ha,ia,ax,z,gz,az⟩,c,hc,ic,cx,u,gu,cu⟩ :=
    chart_answers ez pos over gq protect ((ng F).mpr ⟨h,nh,vh⟩) chart live (mem.mpr hi)
  obtain ⟨m,hm,rfl⟩ := (full ω a).mp ha
  obtain ⟨n,hn',rfl⟩ := (full ω c).mp hc
  exact ⟨⟨m,hm,mem.mp ia,mem.mp ax,back m hm z gz az⟩,
    n,hn',mem.mp ic,fun h => cx (mem.mpr h),back n hn' u gu cu⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
