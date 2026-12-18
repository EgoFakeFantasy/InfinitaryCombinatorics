import NaturalFill

/-! Simultaneously extend the natural stem and add an arbitrary old
function to the promises, then meet the corresponding dense set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
open Localization
variable {ω A T b i s F H n : M.Domain} {U : M.Domain → Prop} {R : BinarySchema 1}

theoremₛ natural_condition (hw : M.IsOmega ω) (pos : Order_d natStemTest R pairs ω A T b)
    (ok : NatStem_d pairs ω s F) {p} (ps : KPair_d M p s F) : M.mem p A := by
  obtain_dep ⟨_,⟨Y,W,P,Q,py,prod,pp,pq,sp⟩,mem,_⟩ := pos
  have inside {t k} (sub : M.MemberSubset k ω) (fn : M.IsSetFunctionFromTo pairs t k ω) :
      M.mem t P := by
    apply (pp t).mpr
    intro v hv
    obtain_dep ⟨i,a,pa⟩ := fn.1.1 v hv
    have e : M.PairMember pairs i a t := ⟨v,pa,hv⟩
    exact (prod v).mpr ⟨i,sub i (fn.input_mem_of_pairMember e),a,
      (py a).mpr ((hw.isOrdinal kp).transitive.memberSubset (fn.output_mem_of_pairMember e)),pa⟩
  obtain_dep ⟨n,hn,fn⟩ := ok.1
  exact (mem p).mpr ⟨(sp p).mpr ⟨s,inside ((hw.isOrdinal kp).transitive.memberSubset hn) fn,F,
    (pq F).mpr (fun f hf => inside (fun _ h => h) (ok.2.2 f hf)),ps⟩,
    s,F,ps,(nat_read Z ω s F).mpr ok⟩

theoremₛ natural_dense (hw : M.IsOmega ω) (pos : Order_d natStemTest R pairs ω A T b)
    (accept : AcceptHigh M R ω) {f} (hi : M.mem i ω) (ff : M.IsSetFunctionFromTo pairs f ω ω)
    (p : M.Domain) (hp : M.mem p A) : ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Demand_d M i f q := by
  have spec := pos
  obtain_dep ⟨_,_,mem,_,edge,_⟩ := spec
  obtain_dep ⟨_,s,F,ps,ok⟩ := (mem p).mp hp
  have data := (nat_read Z ω s F).mp ok
  obtain_dep ⟨t,a,seq,ia,sub,digit⟩ := natural_fill Z hw hi accept data
  obtain_dep ⟨H,ins⟩ := KP.exists_insert kp F f
  obtain_dep ⟨q,qt⟩ := (pairs).total t H
  have hq := natural_condition Z hw pos ⟨seq,ZF.finite_insert_l pairs zf hw data.2.1 ins,
    fun g hg => ((ins g).mp hg).elim (data.2.2 g) (fun eq => eq.symm ▸ ff)⟩ qt
  exact ⟨q,hq,(edge q p).mpr ⟨hq,hp,t,H,s,F,qt,ps,sub,
    fun x h => (ins x).mpr (Or.inl h),digit⟩,
    ⟨t,H,a,qt,(ins f).mpr (Or.inr rfl),ia⟩⟩

theoremₛ natural_meets (hw : M.IsOmega ω) (pos : Order_d natStemTest R pairs ω A T b)
    (accept : AcceptHigh M R ω) (gen : Generic_d M A T A U)
    {f} (hi : M.mem i ω) (ff : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ q, U q ∧ Demand_d M i f q := by
  let ρ := ((Definable.nilEnv i).push i).push f
  let φ : UnarySchema 2 := { code := closedₛ demand_m (.bound 2) (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Demand_d M i f q :=
    readₛ demand_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ q, U q ∧ φ.denote ρ q by
    obtain_dep ⟨q,hq,h⟩ := this
    exact ⟨q,hq,(read q).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,hq,qp,d⟩ := natural_dense Z hw pos accept hi ff p hp
  exact ⟨q,hq,qp,(read q).mpr d⟩

theoremₛ natural_info (pos : Order_d natStemTest R pairs ω A T b)
    (gen : Generic_d M A T A U) {p} (hp : U p) (ps : KPair_d M p s F) :
    NatStem_d pairs ω s F := by
  obtain_dep ⟨_,_,mem,_⟩ := pos
  obtain_dep ⟨_,t,G,pt,ok⟩ := (mem p).mp (gen.proper p hp).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
  exact (nat_read Z ω s F).mp ok

end Stem
end InfinitaryCombinatorics.CountableSupport
