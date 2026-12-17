import BoundLive
import HullDecode

/-! Switching prediction at two successive cuts of the cofinal sequence. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

/- Replace the first l coordinates of a new predictor by g.
All refinements of r inherit those first l answers. -/
variable (M : Structure.{u}) in
set_predicate Agrees_d / agrees_m (l g f) in M :=
  ⟪∀ i ∈ l, ∀ x, entry_sat_l(i,x,g) → entry_sat_l(i,x,f)⟫

variable (M : Structure.{u}) in
set_predicate Option_d / option_m (ω C D V H W q g l r f) in M :=
  ⟪r ∈ D ∧ f ∈ W ∧ entry_sat_l(r,q,V) ∧ hit_sat_l(H,l,r,g) ∧
    agrees_sat_l(l,g,f) ∧ live_sat_l(ω,C,D,V,H,r,f)⟫

theoremₛ splice_prediction (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (T : Table M ω D V H) (hr : M.mem r D) (hg : M.mem g W)
    {l} (hl : M.mem l ω) (hit : Hit_d M H l r g)
    (hf : M.mem f W) (live : Live_d M ω C D V H r f) :
    ∃ v, M.mem v W ∧ Agrees_d M l g v ∧ Live_d M ω C D V H r v := by
  have fg := (space g).mp hg
  have ff := (space f).mp hf
  obtainₛ v,fv,law := ⟪i ∈ ω ↦ x ∈ ω |
    (i ∈ l ∧ entry_sat_l(i,x,g)) ∨ (i ∉ l ∧ entry_sat_l(i,x,f))⟫ using pairs
  case total =>
    intro i hi
    by_cases il : M.mem i l
    · obtain_dep ⟨x,_,ix⟩ := fg.2.2 i hi
      exact ⟨x,.inl ⟨il,ix⟩⟩
    obtain_dep ⟨x,_,ix⟩ := ff.2.2 i hi
    exact ⟨x,.inr ⟨il,ix⟩⟩
  case unique =>
    rintro i _ x y (⟨il,ix⟩ | ⟨il,ix⟩) (⟨jl,iy⟩ | ⟨jl,iy⟩)
    · exact fg.1.2 i x y ix iy
    · exact (jl il).elim
    · exact (il jl).elim
    · exact ff.1.2 i x y ix iy
  case bound =>
    rintro i x _ (⟨_,ix⟩ | ⟨_,ix⟩)
    · exact fg.output_mem_of_pairMember ix
    · exact ff.output_mem_of_pairMember ix
  have same : Agrees_d M l g v := fun i hi x ix =>
    (law i x).mpr ⟨(hw.isOrdinal kp).transitive l hl i hi,.inl ⟨hi,ix⟩⟩
  refine ⟨v,(space v).mpr fv,same,?_⟩
  intro a ha cmp k hk
  obtain_dep ⟨s,hs,sr,sa,answer⟩ := live a ha cmp k hk
  refine ⟨s,hs,sr,sa,?_⟩
  intro i hi
  by_cases il : M.mem i l
  · obtain_dep ⟨x,y,iy,xy,m⟩ := hit i il
    exact ⟨x,y,same i il y iy,xy,T.down r s hr hs sr i x m⟩
  obtain_dep ⟨x,y,iy,xy,m⟩ := answer i hi
  exact ⟨x,y,(law i y).mpr ⟨ff.input_mem_of_pairMember iy,.inr ⟨il,iy⟩⟩,xy,m⟩

/-- For each requested length choose a continuation active in the
*current* quotient whose predictor is already live at the next cut. -/
theoremₛ active_option (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (space : M.IsFunctionSpace pairs W ω ω)
    (_row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (last : Row_link_d pairs β C S D V)
    (before : ∀ G, Generic_d M C S C G → atRow C S G)
    (T : Table M ω D V H) (gen : Generic_d M B R B U)
    (active : Active M B D V U q) (hg : M.mem g W) (live : Live_d M ω B D V H q g)
    {l} (hl : M.mem l ω) :
    ∃ r f, Active M B D V U r ∧ Option_d M ω C D V H W q g l r f := by
  obtain_dep ⟨a,ha,rest⟩ := link.restrict q active.1
  have ga := (active_iff Z link gen active.1 ha rest).mp active
  obtainₛ E,law := ⟪t ∈ B | ∃ r f, option_sat_l(ω,C,D,V,H,W,q,g,l,r,f) ∧
    ∀ x ∈ B, entry_sat_l(r,x,V) → entry_sat_l(t,x,R)⟫
  obtain_dep ⟨t,ut,te⟩ := gen.meets a ga E (by
    intro u hu
    obtain_dep ⟨z,sp⟩ := row_splice_exists_l M zf α u q
    obtain ⟨hz,zq,zu⟩ := link.splice q a u z active.1 rest hu.1 hu.2.2 sp
    have cmp : Cmp_d M D V D q u := ⟨z,⟨hz,fun e => KP.mem_irrefl_d kp D (e ▸ hz),zq⟩,zu⟩
    obtain_dep ⟨p,hp,pq,pu,hit⟩ := live u hu.1 cmp l hl
    obtain_dep ⟨r,hr,rp,f,hf,ready⟩ := live_dense Z enum onto hw next O last before T hp
    have h := T.hit hp hr rp hit
    obtain_dep ⟨v,hv,agree,good⟩ := splice_prediction Z hw space T hr hg hl h hf ready
    obtain_dep ⟨d,hd,dr⟩ := link.restrict r hr
    have du := project_le Z link hr dr hu.1 (O.trans r p u hr hp (link.mem u hu.1) rp pu)
    exact ⟨d,⟨hd,fun eq => KP.mem_irrefl_d kp B (eq ▸ hd),du⟩,(law d).mpr
      ⟨hd,r,v,⟨hr,hv,O.trans r p q hr hp active.1 rp pq,h,agree,good⟩,
        fun _ hx => project_le Z link hr dr hx⟩⟩)
  obtain_dep ⟨_,r,f,opt,low⟩ := (law t).mp te
  exact ⟨r,f,⟨opt.1,fun x hx rx => gen.upward t x ut hx (low x hx rx)⟩,opt⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
