import LocalizationMerge
import MathiasReal

/-! The generic filter meets the demands to include any old function
and to decide a prescribed coordinate, simultaneously. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Localization
open Stem

variable {ω A T b : M.Domain} {U : M.Domain → Prop}

variable (M : Structure.{u}) in
set_predicate Demand_d / demand_m (i f q) in M :=
  ⟪∃ t H a, kpair_sat_l(q,t,H) ∧ f ∈ H ∧ entry_sat_l(i,a,t)⟫

include Z in
theoremₛ common_length (hw : M.IsOmega ω) {n i} (hn : M.mem n ω) (hi : M.mem i ω) :
    ∃ l, M.mem l ω ∧ M.MemberSubset n l ∧ M.mem i l := by
  have ord := hw.isOrdinal kp
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
  rcases KP.ordinal_trichotomy_l kp (ord.mem hn) (ord.mem hk) with e | lt | gt
  · subst k
    exact ⟨n,hn,fun _ h => h,sk.predecessor_mem⟩
  · exact ⟨k,hk,(ord.mem hk).transitive.memberSubset lt,sk.predecessor_mem⟩
  exact ⟨n,hn,fun _ h => h,(ord.mem hn).transitive k gt i sk.predecessor_mem⟩

theoremₛ dense (hw : M.IsOmega ω) (pos : Order_d locStemTest catchTest pairs ω A T b)
    {i f} (hi : M.mem i ω) (ff : M.IsSetFunctionFromTo pairs f ω ω)
    (p : M.Domain) (hp : M.mem p A) : ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Demand_d M i f q := by
  have spec := pos
  obtain_dep ⟨_,_,mem,_,edge,_⟩ := spec
  obtain_dep ⟨_,s,F,ps,ok⟩ := (mem p).mp hp
  obtain_dep ⟨⟨n,hn,sl,room⟩,small,good⟩ := (loc_read Z ω s F).mp ok
  have bound := room_union Z hw small small room room
    (show M.IsUnionOfTwo F F F from fun _ => ⟨Or.inl,fun h => h.elim id id⟩)
  obtain_dep ⟨H,ins⟩ := KP.exists_insert kp F f
  have sm := ZF.finite_insert_l pairs zf hw small ins
  have gd : ∀ g, M.mem g H → M.IsSetFunctionFromTo pairs g ω ω :=
    fun g hg => ((ins g).mp hg).elim (good g) (fun eq => eq.symm ▸ ff)
  obtain_dep ⟨l,hl,nl,il⟩ := common_length Z hw hn hi
  obtain_dep ⟨m,hm,lm,reserve⟩ := enlarge Z hw hl sm
  obtain_dep ⟨t,st,sub,digit⟩ := fill Z hw hn hm (fun x h => lm x (nl x h)) sl good bound
  obtain_dep ⟨q,qt⟩ := (pairs).total t H
  have hq := loc_condition Z hw pos hm st reserve sm gd qt
  obtain_dep ⟨_,_,fn,_⟩ := st
  obtain_dep ⟨a,ia⟩ := (fn.2.1 i).mp (lm i il)
  refine ⟨q,hq,(edge q p).mpr ⟨hq,hp,t,H,s,F,qt,ps,sub,
    fun x h => (ins x).mpr (Or.inl h),?_⟩,t,H,a,qt,(ins f).mpr (Or.inr rfl),ia⟩
  exact fun x hx => (digit x hx).imp_right (fun d g hg => (catch_read Z ω x g).mpr (d g hg))

theoremₛ meets (hw : M.IsOmega ω) (pos : Order_d locStemTest catchTest pairs ω A T b)
    (gen : Generic_d M A T A U) {i f} (hi : M.mem i ω)
    (ff : M.IsSetFunctionFromTo pairs f ω ω) : ∃ q, U q ∧ Demand_d M i f q := by
  let ρ := ((Definable.nilEnv i).push i).push f
  let φ : UnarySchema 2 := { code := closedₛ demand_m (.bound 2) (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Demand_d M i f q :=
    readₛ demand_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ q, U q ∧ φ.denote ρ q by
    obtain_dep ⟨q,hq,h⟩ := this
    exact ⟨q,hq,(read q).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,hq,qp,goal⟩ := dense Z hw pos hi ff p hp
  exact ⟨q,hq,qp,(read q).mpr goal⟩

end Localization
end InfinitaryCombinatorics.CountableSupport
