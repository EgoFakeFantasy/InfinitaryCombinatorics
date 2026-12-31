import ChartName
import LaverSplitBase

/-! Exact interpretation of the projected chart. -/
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

/-- Evaluate the chart in the actual prefix generic. It records
exactly those positive marks whose first coordinates are active. -/
theoremₛ chart_value (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (name : ChartName_d M ω α B b t D H h)
    (gen : Generic_d M B R B U) (e : M.Domain → (later).Domain)
    (chk : ∀ x c, Check_d M b x c → Qval_d M B R B U c (e x))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {Q F : (later).Domain} (va : Qval_d M B R B U A Q) (vh : Qval_d M B R B U h F) :
    Laver.Chart_d (later) (e ω) Q F ∧
    ∀ n, M.mem n ω → ∀ y, Entry_d (later) (e n) y F ↔
      ∃ d a s, M.mem d D ∧ U a ∧ Row_append_d M α t a s d ∧
        Qval_d M B R B U s y ∧ RowHit_d M H b n d := by
  have valid {d a s} (hd : M.mem d D) (ga : U a) (app : Row_append_d M α t a s d) :
      Name_d M B s ∧ Mem_force_d M B R B a s A := by
    obtain ⟨sl,mem,_⟩ := row_repr_decode_l zf row two repr hd (gen.proper a ga).1 app
    exact ⟨⟨L,sl,two.closed⟩,mem⟩
  have unpack z (hz : z ∈ F) :
      ∃ n d a s y, M.mem n ω ∧ M.mem d D ∧ U a ∧ Row_append_d M α t a s d ∧
        Qval_d M B R B U s y ∧ RowHit_d M H b n d ∧ KPair_d (later) z (e n) y := by
    obtain_dep ⟨u,a,ua,ga,vu⟩ := (qval_mem_l row.order zf gen vh).mp hz
    obtain_dep ⟨_,n,hn,d,hd,s,c,app,hit,cc,pair⟩ := (name.2 u a).mp ua
    obtain_dep ⟨y,vs⟩ := name_value_l (R := R) (z := B) (U := U) (valid hd ga app).1
    exact ⟨n,d,a,s,y,hn,hd,ga,app,vs,hit,nkpair_val_l row.order zf gen pair (chk n c cc) vs vu⟩
  constructor
  · intro z hz
    obtain_dep ⟨n,d,a,s,y,hn,hd,ga,app,vs,_,key⟩ := unpack z hz
    exact ⟨e n,(image_member_l e inj full).mpr hn,y,(qval_mem_forcing_l row.order zf gen vs va).mp
      ⟨a,ga,(valid hd ga app).2⟩,key⟩
  intro n hn y
  constructor
  · rintro ⟨z,key,hz⟩
    obtain_dep ⟨i,d,a,s,x,_,hd,ga,app,vs,hit,key'⟩ := unpack z hz
    obtain ⟨eq,rfl⟩ := kpair_injective_l (later) key key'
    have same := inj eq
    subst i
    exact ⟨d,a,s,hd,ga,app,vs,hit⟩
  rintro ⟨d,a,s,hd,ga,app,vs,hit⟩
  obtain_dep ⟨c,cc,nc,_⟩ := zf_check_l M zf row.base n
  obtain_dep ⟨u,pair⟩ := nkpair_l M zf B c s
  have nu := nkpair_name_l M zf nc (valid hd ga app).1 pair
  obtain_dep ⟨z,vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  exact ⟨z,nkpair_val_l row.order zf gen pair (chk n c cc) vs vu,(qval_mem_l row.order zf gen vh).mpr
    ⟨u,a,(name.2 u a).mpr ⟨(gen.proper a ga).1,n,hn,d,hd,s,c,app,hit,cc,pair⟩,ga,vu⟩⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
