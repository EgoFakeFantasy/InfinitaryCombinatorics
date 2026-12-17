import NaturalGeneric
import SplitTransport

/-! Natural stems with cofinally many choices. A single choice can
respect every promise, exceed an old bound and lie in a prescribed
infinite set. -/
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
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

def Sequence (I : kpair_convention_l.Interpretation M) (ω s : M.Domain) : Prop :=
  ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I s n ω

/-- Each promise permits all sufficiently high digits, uniformly over a
fixed side condition at each individual coordinate. -/
def HighTail (M : Structure.{u}) (R : BinarySchema 1) (ω F : M.Domain) : Prop :=
  ∀ i, M.mem i ω → ∃ m, M.mem m ω ∧
    ∀ a, M.mem a ω → M.mem m a → ∀ v, KPair_d M v i a →
      ∀ f, M.mem f F → Admits (M := M) R ω v f

def HighSide (I : kpair_convention_l.Interpretation M) (C R : BinarySchema 1) (ω : M.Domain) : Prop :=
  ∀ s F, Admits (M := M) C ω s F → Sequence I ω s ∧ HighTail M R ω F ∧
    ∀ t, Sequence I ω t → Admits (M := M) C ω t F

theoremₛ natural_side (hw : M.IsOmega ω) (accept : AcceptHigh M R ω) :
    HighSide pairs natStemTest R ω := by
  intro s F h
  obtain ⟨seq,fin,all⟩ := (nat_read Z ω s F).mp h
  refine ⟨seq,?_,fun t ht => (nat_read Z ω t F).mpr ⟨ht,fin,all⟩⟩
  intro i hi
  obtain_dep ⟨m,hm,top⟩ := high Z hw hi fin all
  exact ⟨m,hm,fun a ha ma v va f hf => accept i a v f hi ha va
    (fun x fx => ((hw.isOrdinal kp).mem ha).transitive m ma x (top f hf x fx))⟩

/-- Reuse the old side condition as a member of the actual pool. -/
theoremₛ replace_stem (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) (hp : M.mem p A) (ps : KPair_d M p s F)
    (seq : Sequence pairs ω t) (qt : KPair_d M q t F) : M.mem q A := by
  obtain_dep ⟨_,⟨Y,W,P,Q,py,prod,pp,_,sp⟩,mem,_⟩ := pos
  obtain_dep ⟨pool,u,G,pu,ok⟩ := (mem p).mp hp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pu
  obtain_dep ⟨u,_,G,hG,pu⟩ := (sp p).mp pool
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pu
  refine (mem q).mpr ⟨(sp q).mpr ⟨t,(pp t).mpr ?_,F,hG,qt⟩,
    t,F,qt,(side s F ok).2.2 t seq⟩
  intro v hv
  obtain_dep ⟨n,hn,fn⟩ := seq
  obtain_dep ⟨i,a,ia⟩ := fn.1.1 v hv
  have e : Entry_d M i a t := ⟨v,ia,hv⟩
  have ord := hw.isOrdinal kp
  exact (prod v).mpr ⟨i,ord.transitive n hn i (fn.input_mem_of_pairMember e),
    a,(py a).mpr (ord.transitive.memberSubset (fn.output_mem_of_pairMember e)),ia⟩

variable (M : Structure.{u}) (R : BinarySchema 1) in
set_predicate NewDigit_d / newDigit_m (ω F Y g i a) in M using R :=
  ⟪a ∈ Y ∧ (∃ x, entry_sat_l(i,x,g) ∧ x ∈ a) ∧
    ∀ v, kpair_sat_l(v,i,a) → ∀ f ∈ F, binary_pred_anchor_l(rowₛ[ω],v,f,ω)⟫

theoremₛ new_digit (hw : M.IsOmega ω) (tail : HighTail M R ω F) {Y g}
    (inf : InfiniteReal_d M ω Y) (fg : M.IsSetFunctionFromTo pairs g ω ω)
    (hi : M.mem i ω) : ∃ a, M.mem a ω ∧ NewDigit_d M R ω F Y g i a := by
  obtain_dep ⟨m,hm,above⟩ := tail i hi
  obtain_dep ⟨x,hx,ix⟩ := fg.2.2 i hi
  obtain_dep ⟨k,hk,mk,xk⟩ := above_two Z hw hm hx
  obtain_dep ⟨a,ay,ka⟩ := inf.2 k hk
  have ha := inf.1 a ay
  have ord := hw.isOrdinal kp
  have ma := (ord.mem ha).transitive k ka m mk
  exact ⟨a,ha,ay,⟨x,ix,(ord.mem ha).transitive k ka x xk⟩,above a ha ma⟩

end Stem

end InfinitaryCombinatorics.CountableSupport
