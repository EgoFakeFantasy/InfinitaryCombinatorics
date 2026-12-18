import GuardedPreservation
import LaverSplitBase

/-! Turning terminal positive decisions into a name for a table over the last forcing. -/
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

section
variable (M : Structure.{u})
private set_predicate PairCode_d / pairCode_m (B b y u) in M :=
  ⟪∃ n s c, kpair_sat_l(y,n,s) ∧ check_sat_l(b,n,c) ∧ nkpair_sat_l(B,c,s,u)⟫

set_predicate ChartEdge_d / chartEdge_m (ω α B b t D H u a) in M :=
  ⟪∃ n ∈ ω, ∃ d ∈ D, ∃ s c, row_append_sat_l(α,t,a,s,d) ∧
    rowHit_sat_l(H,b,n,d) ∧ check_sat_l(b,n,c) ∧ nkpair_sat_l(B,c,s,u)⟫

set_predicate ChartName_d / chartName_m (ω α B b t D H h) in M :=
  ⟪name_sat_l(B,h) ∧ ∀ u a, entry_sat_l(u,a,h) ↔ a ∈ B ∧
    chartEdge_sat_l(ω,α,B,b,t,D,H,u,a)⟫
end

include Z in
/-- Collect the possible ordered-pair names before assigning them
their activating conditions. Only the numeral is a check name. -/
private theoremₛ pair_codes (hb : M.mem b B) (ω L : M.Domain) :
    ∃ K, ∀ n s c u, M.mem n ω → M.mem s L → Check_d M b n c → Nkpair_d M B c s u → M.mem u K := by
  obtainₛ P,prod := ⟪ω × L⟫ using pairs
  obtainₛ K,law := ⟪y ∈ P ↦ u | PairCode_d(B,b,y,u)⟫
  case total =>
    intro y hy
    obtain_dep ⟨n,_,s,_,key⟩ := (prod y).mp hy
    obtain_dep ⟨c,chk,_⟩ := zf_check_l M zf hb n
    obtain_dep ⟨u,pair⟩ := nkpair_l M zf B c s
    exact ⟨u,n,s,c,key,chk,pair⟩
  case unique =>
    rintro y _ u v ⟨n,s,c,key,chk,x⟩ ⟨n',s',c',key',chk',x'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    have eq := check_unique_l M Z.1 (check_ind_l M zf) b n c c' chk chk'
    subst c'
    exact nkpair_unique_l M Z.1 x x'
  refine ⟨K,?_⟩
  intro n s c u hn hs chk x
  obtain_dep ⟨y,key⟩ := (pairs).total n s
  exact (law u).mpr ⟨y,(prod y).mpr ⟨n,hn,s,hs,key⟩,n,s,c,key,chk,x⟩

include Z in
theoremₛ chart_name (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (ω H : M.Domain) :
    ∃ h, ChartName_d M ω α B b t D H h := by
  obtain_dep ⟨K,cap⟩ := pair_codes Z row.base ω L
  let ρ := (((((((Definable.nilEnv b).push ω).push α).push B).push b).push t).push D).push H
  let φ : BinarySchema 7 := {
    code := closedₛ chartEdge_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel u a : φ.denote ρ u a ↔ ChartEdge_d M ω α B b t D H u a :=
    readₛ chartEdge_sat_l M Z.1 ((ρ.push u).push a)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,graph,edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ B K
  refine ⟨h,(name_unfold_l M (name_ops_l M zf) B h).mpr ?_,?_⟩
  · intro z hz
    obtain_dep ⟨u,a,_,ab,key,ha⟩ := (graph z).mp hz
    obtain_dep ⟨n,_,d,hd,s,c,app,_,chk,pair⟩ := (rel u a).mp ha
    have ns : Name_d M B s := ⟨L,(row_repr_decode_l zf row two repr hd ab app).1,two.closed⟩
    exact ⟨u,a,key,ab,nkpair_name_l M zf (check_name_l M (check_range_l M zf) row.base chk) ns pair⟩
  intro u a
  refine (edge u a).trans ⟨fun e => ⟨e.2.1,(rel u a).mp e.2.2⟩,?_⟩
  rintro ⟨ab,test⟩
  obtain_dep ⟨n,hn,d,hd,s,c,app,_,chk,pair⟩ := id test
  exact ⟨cap n s c u hn (row_repr_decode_l zf row two repr hd ab app).1 chk pair,
    ab,(rel u a).mpr test⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
